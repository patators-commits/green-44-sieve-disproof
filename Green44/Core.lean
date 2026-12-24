module

public import Green44.Defs
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 32768

namespace Green44

open Finset

/-! 1. Finite factorial-GCD primality certificate. -/

/-- Balanced binary-tree indicator sum over dyadic intervals. -/
noncomputable def hits (f : ℕ → Bool) (d : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ)
    (fun a => (f a).toNat)
    (fun k prev a => prev a + prev (a + 2 ^ k))
    d

theorem hits_zero (f : ℕ → Bool) (a : ℕ) :
    hits f 0 a = (f a).toNat := by
  rfl

theorem hits_succ (f : ℕ → Bool) (d a : ℕ) :
    hits f (d + 1) a =
      hits f d a + hits f d (a + 2 ^ d) := by
  rfl

def pool (f : ℕ → Bool) (d a : ℕ) : Finset ℕ :=
  (Finset.Ico a (a + 2 ^ d)).filter (fun x => f x = true)

theorem card_pool (f : ℕ → Bool) (d a : ℕ) :
    (pool f d a).card = hits f d a := by
  induction d generalizing a with
  | zero =>
      have he : Finset.Ico a (a + 2 ^ 0) = {a} := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_singleton, pow_zero]
        omega
      unfold pool
      rw [he, hits_zero]
      cases h : f a <;>
        simp [Finset.filter_singleton, h, Bool.toNat]
  | succ d ih =>
      have he :
          pool f (d + 1) a =
            pool f d a ∪ pool f d (a + 2 ^ d) := by
        ext x
        simp only [pool, Finset.mem_filter, Finset.mem_Ico,
          Finset.mem_union, pow_succ]
        by_cases h : f x = true
        · simp only [h, and_true]
          omega
        · simp [h]
      have hd :
          Disjoint (pool f d a) (pool f d (a + 2 ^ d)) := by
        apply Finset.disjoint_left.mpr
        intro x hx hy
        simp only [pool, Finset.mem_filter, Finset.mem_Ico] at hx hy
        omega
      calc
        (pool f (d + 1) a).card =
            (pool f d a ∪ pool f d (a + 2 ^ d)).card :=
          congrArg Finset.card he
        _ = (pool f d a).card +
            (pool f d (a + 2 ^ d)).card :=
          Finset.card_union_of_disjoint hd
        _ = hits f d a + hits f d (a + 2 ^ d) := by
          rw [ih a, ih (a + 2 ^ d)]
        _ = hits f (d + 1) a :=
          (hits_succ f d a).symm

/-- Primality certificate via coprimality with 177! below 178^2. -/
theorem prime_of_gcd_factorial
    {a : ℕ}
    (ha : 178 ≤ a)
    (hb : a < 178 ^ 2)
    (hg : Nat.gcd a (Nat.factorial 177) = 1) :
    a.Prime := by
  have small :
      ∀ d : ℕ, 0 < d → d ∣ a → d ≤ 177 → d = 1 := by
    intro d hd hda hd177
    have hdf : d ∣ Nat.factorial 177 :=
      Nat.dvd_factorial hd hd177
    have h : d ∣ Nat.gcd a (Nat.factorial 177) :=
      Nat.dvd_gcd hda hdf
    rw [hg] at h
    exact Nat.dvd_one.mp h
  apply Nat.prime_def_lt.mpr
  refine ⟨by omega, ?_⟩
  intro d hd hda
  have hdpos : 0 < d :=
    Nat.pos_of_dvd_of_pos hda (by omega)
  by_cases hd177 : d ≤ 177
  · exact small d hdpos hda hd177
  · obtain ⟨k, hk⟩ := hda
    have hka : k ∣ a :=
      ⟨d, hk.trans (Nat.mul_comm d k)⟩
    have hkpos : 0 < k :=
      Nat.pos_of_dvd_of_pos hka (by omega)
    have hk177 : k ≤ 177 := by
      by_contra h
      have hh : 178 * 178 ≤ d * k :=
        Nat.mul_le_mul (by omega) (by omega)
      have hb' : a < 178 * 178 := by
        simpa only [pow_two] using hb
      exact (Nat.not_le_of_lt hb') (hk.symm ▸ hh)
    have hk1 := small k hkpos hka hk177
    rw [hk1, Nat.mul_one] at hk
    omega

/-- All primes in the inspected window. -/
def wholeWindow (n : ℕ) : Bool :=
  decide (n ≤ 31607) &&
    (Nat.gcd n (Nat.factorial 177) == 1)

/-- First 999 primes of the window together with the top anchor prime 31607. -/
def selected (n : ℕ) : Bool :=
  (decide (n < 30161) || (n == 31607)) &&
    (Nat.gcd n (Nat.factorial 177) == 1)

theorem wholeWindow_count :
    hits wholeWindow 14 20011 = 1139 := by
  decide +kernel

theorem selected_count :
    hits selected 14 20011 = 1000 := by
  decide +kernel

def primes : Finset ℕ :=
  pool selected 14 20011

theorem primes_card : primes.card = 1000 := by
  unfold primes
  exact (card_pool selected 14 20011).trans selected_count

theorem mem_primes_iff {n : ℕ} :
    n ∈ primes ↔
      (20011 ≤ n ∧ n < 20011 + 2 ^ 14) ∧
        selected n = true := by
  unfold primes pool
  rw [Finset.mem_filter, Finset.mem_Ico]

theorem selected_iff {n : ℕ} :
    selected n = true ↔
      (n < 30161 ∨ n = 31607) ∧
        Nat.gcd n (Nat.factorial 177) = 1 := by
  simp only [selected, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, beq_iff_eq]

theorem primes_spec {n : ℕ} (hn : n ∈ primes) :
    20011 ≤ n ∧ n ≤ 31607 ∧ n.Prime := by
  obtain ⟨⟨hl, _⟩, hs⟩ := mem_primes_iff.mp hn
  obtain ⟨hr, hg⟩ := selected_iff.mp hs
  have hu : n ≤ 31607 := by omega
  refine ⟨hl, hu, ?_⟩
  apply prime_of_gcd_factorial (by omega) _ hg
  have hb : (31607 : ℕ) < 178 ^ 2 := by decide
  exact lt_of_le_of_lt hu hb

theorem anchor₁ : 20011 ∈ primes := by
  apply mem_primes_iff.mpr
  decide +kernel

theorem anchor₂ : 25013 ∈ primes := by
  apply mem_primes_iff.mpr
  decide +kernel

theorem anchor₃ : 31607 ∈ primes := by
  apply mem_primes_iff.mpr
  decide +kernel

/-! 2. Strictly increasing enumeration of the 1,000 primes. -/

noncomputable def embedding : Idx ↪o ℕ :=
  primes.orderEmbOfFin primes_card

noncomputable def p : Idx → ℕ :=
  fun i => embedding i

theorem p_mem (i : Idx) : p i ∈ primes := by
  exact primes.orderEmbOfFin_mem primes_card i

theorem p_strict : StrictMono p :=
  embedding.strictMono

theorem p_prime (i : Idx) : (p i).Prime :=
  (primes_spec (p_mem i)).2.2

theorem p_lower (i : Idx) : 20011 ≤ p i :=
  (primes_spec (p_mem i)).1

theorem p_upper (i : Idx) : p i ≤ 31607 :=
  (primes_spec (p_mem i)).2.1

theorem p_pos (i : Idx) : 0 < p i :=
  (p_prime i).pos

theorem p_image :
    Finset.univ.image p = primes := by
  apply Finset.eq_of_subset_of_card_le
  · intro n hn
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hn
    exact p_mem i
  · rw [Finset.card_image_of_injective _ p_strict.injective,
      Finset.card_univ, primes_card]
    simp only [Idx, Fintype.card_fin, le_refl]

theorem p_surj {n : ℕ} (hn : n ∈ primes) :
    ∃ i : Idx, p i = n := by
  rw [← p_image] at hn
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hn
  exact ⟨i, hi⟩

theorem p_power :
    (p 999) ^ 10 < (100000 : ℕ) ^ 9 := by
  have h := Nat.pow_le_pow_left (p_upper 999) 10
  have hc : (31607 : ℕ) ^ 10 < 100000 ^ 9 := by
    decide +kernel
  exact lt_of_le_of_lt h hc

/-! 3. Upper-half forbidden residue classes and their cardinalities. -/

def cut (m : ℕ) : ℕ :=
  (m + 1) / 2

theorem cut_pos {m : ℕ} (hm : 0 < m) :
    0 < cut m := by
  unfold cut
  omega

theorem cut_le (m : ℕ) : cut m ≤ m := by
  unfold cut
  omega

def banned (m : ℕ) : Finset (ZMod m) :=
  (Finset.Ico (cut m) m).image
    (fun x : ℕ => (x : ZMod m))

theorem banned_card {m : ℕ} (hm : 0 < m) :
    (banned m).card = m / 2 := by
  let _ : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have hi :
      Set.InjOn (fun x : ℕ => (x : ZMod m))
        (↑(Finset.Ico (cut m) m) : Set ℕ) := by
    intro x hx y hy hxy
    have hx' : x < m := (Finset.mem_Ico.mp hx).2
    have hy' : y < m := (Finset.mem_Ico.mp hy).2
    have h := congrArg (fun z : ZMod m => z.val) hxy
    change (x : ZMod m).val = (y : ZMod m).val at h
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hy'] at h
    exact h
  unfold banned
  rw [Finset.card_image_of_injOn hi, Nat.card_Ico]
  unfold cut
  omega

theorem cast_mod {m : ℕ} (x : ℕ) :
    ((x % m : ℕ) : ZMod m) = (x : ZMod m) := by
  calc
    ((x % m : ℕ) : ZMod m) =
        ((x % m + m * (x / m) : ℕ) : ZMod m) := by
          simp only [Nat.cast_add, Nat.cast_mul,
            ZMod.natCast_self, zero_mul, add_zero]
    _ = (x : ZMod m) := by
      rw [Nat.mod_add_div]

theorem pass_iff {m x : ℕ} (hm : 0 < m) :
    (x : ZMod m) ∉ banned m ↔ x % m < cut m := by
  let _ : NeZero m := ⟨Nat.ne_of_gt hm⟩
  constructor
  · intro h
    by_contra hn
    apply h
    unfold banned
    apply Finset.mem_image.mpr
    exact ⟨x % m, Finset.mem_Ico.mpr
      ⟨by omega, Nat.mod_lt x hm⟩, cast_mod x⟩
  · intro hx h
    unfold banned at h
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp h
    obtain ⟨hyl, hyu⟩ := Finset.mem_Ico.mp hy
    have hv := congrArg (fun z : ZMod m => z.val) he
    change (y : ZMod m).val = (x : ZMod m).val at hv
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt hyu] at hv
    omega

def sieve {ι : Type} [Fintype ι]
    (N : ℕ) (q : ι → ℕ)
    (A : (i : ι) → Finset (ZMod (q i))) : Finset ℕ :=
  (Finset.Icc 1 N).filter
    (fun x => ∀ i, (x : ZMod (q i)) ∉ A i)

def lowerSieve {ι : Type} [Fintype ι]
    (N : ℕ) (q : ι → ℕ) : Finset ℕ :=
  sieve N q (fun i => banned (q i))

theorem mem_lowerSieve {ι : Type} [Fintype ι]
    {N x : ℕ} {q : ι → ℕ}
    (hq : ∀ i, 0 < q i) :
    x ∈ lowerSieve N q ↔
      1 ≤ x ∧ x ≤ N ∧ ∀ i, x % q i < cut (q i) := by
  unfold lowerSieve sieve
  rw [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hx, hn⟩, h⟩
    exact ⟨hx, hn, fun i => (pass_iff (hq i)).mp (h i)⟩
  · rintro ⟨hx, hn, h⟩
    exact ⟨⟨hx, hn⟩, fun i => (pass_iff (hq i)).mpr (h i)⟩

/-! 4. Arithmetic of surviving residue intervals. -/

theorem avoid_block {x m : ℕ}
    (hx : x % m < cut m) (k : ℕ) :
    x < k * m + cut m ∨ (k + 1) * m ≤ x := by
  have he : x % m + (x / m) * m = x := by
    rw [Nat.mul_comm (x / m)]
    exact Nat.mod_add_div x m
  by_cases h : x / m ≤ k
  · have hmul := Nat.mul_le_mul_right m h
    left
    omega
  · have hmul := Nat.mul_le_mul_right m
        (show k + 1 ≤ x / m by omega)
    right
    omega

theorem pass_block {x m k : ℕ}
    (hm : 0 < m)
    (hl : k * m ≤ x)
    (hu : x < k * m + cut m) :
    x % m < cut m := by
  have he : x % m + (x / m) * m = x := by
    rw [Nat.mul_comm (x / m)]
    exact Nat.mod_add_div x m
  have hr := Nat.mod_lt x hm
  have hc := cut_le m
  have hq : x / m = k := by
    rcases lt_trichotomy (x / m) k with h | h | h
    · have hh := Nat.mul_le_mul_right m
          (show x / m + 1 ≤ k by omega)
      rw [Nat.add_mul, Nat.one_mul] at hh
      omega
    · exact h
    · have hh := Nat.mul_le_mul_right m
          (show k + 1 ≤ x / m by omega)
      rw [Nat.add_mul, Nat.one_mul] at hh
      omega
  rw [hq] at he
  omega

/-! 5. Explicit counterexample witness at N = 100000. -/

theorem prefix_subset :
    Finset.Icc 1 10005 ⊆ lowerSieve 100000 p := by
  intro x hx
  obtain ⟨hx1, hx2⟩ := Finset.mem_Icc.mp hx
  apply (mem_lowerSieve p_pos).mpr
  refine ⟨hx1, by omega, ?_⟩
  intro i
  have hp := p_lower i
  rw [Nat.mod_eq_of_lt (show x < p i by omega)]
  unfold cut
  omega

/-- Three anchor primes (20011, 25013, 31607) eliminate every integer in (10005, 100000]. -/
theorem anchors_upper {x : ℕ}
    (hn : x ≤ 100000)
    (h₁ : x % 20011 < cut 20011)
    (h₂ : x % 25013 < cut 25013)
    (h₃ : x % 31607 < cut 31607) :
    x ≤ 10005 := by
  have a0 : x < 10006 ∨ 20011 ≤ x :=
    avoid_block h₁ 0
  have a1 : x < 30017 ∨ 40022 ≤ x :=
    avoid_block h₁ 1
  have a3 : x < 70039 ∨ 80044 ≤ x :=
    avoid_block h₁ 3
  have a4 : x < 90050 ∨ 100055 ≤ x :=
    avoid_block h₁ 4
  have b1 : x < 37520 ∨ 50026 ≤ x :=
    avoid_block h₂ 1
  have b2 : x < 62533 ∨ 75039 ≤ x :=
    avoid_block h₂ 2
  have c0 : x < 15804 ∨ 31607 ≤ x :=
    avoid_block h₃ 0
  have c1 : x < 47411 ∨ 63214 ≤ x :=
    avoid_block h₃ 1
  have c2 : x < 79018 ∨ 94821 ≤ x :=
    avoid_block h₃ 2
  by_contra h
  have l0 : 20011 ≤ x := a0.resolve_left (by omega)
  have l1 : 31607 ≤ x := c0.resolve_left (by omega)
  have l2 : 40022 ≤ x := a1.resolve_left (by omega)
  have l3 : 50026 ≤ x := b1.resolve_left (by omega)
  have l4 : 63214 ≤ x := c1.resolve_left (by omega)
  have l5 : 75039 ≤ x := b2.resolve_left (by omega)
  have l6 : 80044 ≤ x := a3.resolve_left (by omega)
  have l7 : 94821 ≤ x := c2.resolve_left (by omega)
  have l8 : 100055 ≤ x := a4.resolve_left (by omega)
  omega

theorem exact_survivors :
    lowerSieve 100000 p = Finset.Icc 1 10005 := by
  apply Finset.Subset.antisymm
  · intro x hx
    obtain ⟨hx1, hn, hs⟩ :=
      (mem_lowerSieve p_pos).mp hx
    have hall : ∀ n ∈ primes, x % n < cut n := by
      intro n hmem
      obtain ⟨i, hi⟩ := p_surj hmem
      rw [← hi]
      exact hs i
    exact Finset.mem_Icc.mpr
      ⟨hx1, anchors_upper hn
        (hall 20011 anchor₁)
        (hall 25013 anchor₂)
        (hall 31607 anchor₃)⟩
  · exact prefix_subset

theorem exact_card :
    (lowerSieve 100000 p).card = 10005 := by
  rw [exact_survivors, Nat.card_Icc]

theorem exact_excess :
    10 * (lowerSieve 100000 p).card = 100000 + 50 := by
  rw [exact_card]

/-- Equivalence of Finset filter predicates independently of Decidable instances. -/
private theorem sieve_fin_eq
    (N : ℕ) (q : Fin 1000 → ℕ)
    (A : (i : Fin 1000) → Finset (ZMod (q i))) :
    (Finset.Icc 1 N).filter
        (fun x => ∀ i, (x : ZMod (q i)) ∉ A i) =
      sieve N q A := by
  ext x
  simp only [sieve, Finset.mem_filter]

/-- Unconditional refutation of Green's Open Problem 44. -/
theorem not_green_44_proof :
    ¬ (∀ (N : ℕ) (q : Fin 1000 → ℕ)
        (A : (i : Fin 1000) → Finset (ZMod (q i))),
      let remaining := (Finset.Icc 1 N).filter
        (fun x => ∀ i, (x : ZMod (q i)) ∉ A i)
      (∀ i, (q i).Prime) →
      StrictMono q →
      (q 999) ^ 10 < N ^ 9 →
      (∀ i, (A i).card = (q i) / 2) →
      10 * remaining.card ≤ N) := by
  intro H
  have h := H 100000 p (fun i => banned (p i))
    p_prime p_strict p_power
    (fun i => banned_card (p_pos i))
  rw [sieve_fin_eq] at h
  change 10 * (lowerSieve 100000 p).card ≤ 100000 at h
  rw [exact_card] at h
  omega

/-! 6. Unconditional interval-band combinatorial kernel. -/

def band (N m P k : ℕ) : Finset ℕ :=
  Finset.Ico (k * P) (min (N + 1) (k * m + cut m))

def bands (N m P : ℕ) : Finset ℕ :=
  (Finset.range (N / m + 1)).biUnion (band N m P)

def weight (N m P : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (N / m + 1),
    (min (N + 1) (k * m + cut m) - k * P)

theorem band_card (N m P k : ℕ) :
    (band N m P k).card =
      min (N + 1) (k * m + cut m) - k * P := by
  unfold band
  rw [Nat.card_Ico]

theorem band_disjoint {N m P i j : ℕ}
    (hmp : m ≤ P) (hij : i < j) :
    Disjoint (band N m P i) (band N m P j) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  unfold band at hx hy
  have hx' := (Finset.mem_Ico.mp hx).2
  have hy' := (Finset.mem_Ico.mp hy).1
  have hx'' : x < i * m + cut m :=
    lt_of_lt_of_le hx' (min_le_right _ _)
  have h₁ := Nat.mul_le_mul_right m
    (show i + 1 ≤ j by omega)
  have h₂ := Nat.mul_le_mul_left j hmp
  have hc := cut_le m
  rw [Nat.add_mul, Nat.one_mul] at h₁
  omega

theorem bands_card {N m P : ℕ} (hmp : m ≤ P) :
    (bands N m P).card = weight N m P := by
  have hd :
      Set.PairwiseDisjoint
        (↑(Finset.range (N / m + 1)) : Set ℕ)
        (band N m P) := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact band_disjoint hmp h
    · exact (band_disjoint hmp h).symm
  unfold bands weight
  rw [Finset.card_biUnion hd]
  apply Finset.sum_congr rfl
  intro k _
  exact band_card N m P k

theorem mem_with_zero {ι : Type} [Fintype ι]
    {N x : ℕ} {q : ι → ℕ} (hq : ∀ i, 0 < q i) :
    x ∈ insert 0 (lowerSieve N q) ↔
      x ≤ N ∧ ∀ i, x % q i < cut (q i) := by
  rw [Finset.mem_insert, mem_lowerSieve hq]
  constructor
  · rintro (rfl | ⟨_, hn, h⟩)
    · refine ⟨Nat.zero_le _, ?_⟩
      intro i
      rw [Nat.zero_mod]
      exact cut_pos (hq i)
    · exact ⟨hn, h⟩
  · rintro ⟨hn, h⟩
    by_cases hx : x = 0
    · exact Or.inl hx
    · exact Or.inr ⟨by omega, hn, h⟩

theorem card_with_zero {ι : Type} [Fintype ι]
    (N : ℕ) (q : ι → ℕ) :
    (insert 0 (lowerSieve N q)).card =
      (lowerSieve N q).card + 1 := by
  apply Finset.card_insert_of_notMem
  intro h
  unfold lowerSieve sieve at h
  have hx := (Finset.mem_filter.mp h).1
  have hh := (Finset.mem_Icc.mp hx).1
  omega

theorem bands_subset {ι : Type} [Fintype ι]
    {N m P : ℕ} {q : ι → ℕ}
    (hm : 0 < m)
    (hl : ∀ i, m ≤ q i)
    (hu : ∀ i, q i ≤ P) :
    bands N m P ⊆ insert 0 (lowerSieve N q) := by
  have hq : ∀ i, 0 < q i :=
    fun i => lt_of_lt_of_le hm (hl i)
  intro x hx
  unfold bands at hx
  obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hx
  unfold band at hk
  obtain ⟨hkl, hku⟩ := Finset.mem_Ico.mp hk
  have hn : x < N + 1 :=
    lt_of_lt_of_le hku (min_le_left _ _)
  have hx' : x < k * m + cut m :=
    lt_of_lt_of_le hku (min_le_right _ _)
  apply (mem_with_zero hq).mpr
  refine ⟨by omega, ?_⟩
  intro i
  have h₁ := Nat.mul_le_mul_left k (hu i)
  have h₂ := Nat.mul_le_mul_left k (hl i)
  have h₃ : cut m ≤ cut (q i) := by
    have hi := hl i
    unfold cut
    omega
  apply pass_block (k := k) (hq i)
  · exact le_trans h₁ hkl
  · exact lt_of_lt_of_le hx' (Nat.add_le_add h₂ h₃)

theorem strip_lower {ι : Type} [Fintype ι]
    {N m P : ℕ} {q : ι → ℕ}
    (hm : 0 < m) (hmp : m ≤ P)
    (hl : ∀ i, m ≤ q i)
    (hu : ∀ i, q i ≤ P) :
    weight N m P ≤ (lowerSieve N q).card + 1 := by
  have h := Finset.card_le_card
    (bands_subset (N := N) hm hl hu)
  rw [bands_card hmp, card_with_zero] at h
  exact h

/-! 7. Adjacent prime-gap chain control. -/

inductive Chain {ι : Type} (q : ι → ℕ)
    (t : ℕ) (a : ι) : ι → Prop
  | start : Chain q t a a
  | step {i j : ι}
      (prev : Chain q t a i)
      (mono : q i ≤ q j)
      (gap : t * (q j - q i) ≤ (q j - 1) / 2) :
      Chain q t a j

theorem gap_step {x u v k t : ℕ}
    (huv : u ≤ v)
    (hkt : k ≤ t)
    (hgap : t * (v - u) ≤ (v - 1) / 2)
    (hx : x % v < cut v)
    (hlo : k * u ≤ x) :
    k * v ≤ x := by
  cases k with
  | zero => simp
  | succ k =>
      have hg : (k + 1) * (v - u) ≤ (v - 1) / 2 :=
        le_trans (Nat.mul_le_mul_right (v - u) hkt) hgap
      have hb : (k + 1) * v ≤ x + (v - 1) / 2 := by
        calc
          (k + 1) * v =
              (k + 1) * u + (k + 1) * (v - u) := by
            rw [← Nat.mul_add, Nat.add_sub_of_le huv]
          _ ≤ x + (v - 1) / 2 :=
            Nat.add_le_add hlo hg
      have hc : cut v + (v - 1) / 2 ≤ v := by
        unfold cut
        omega
      rcases avoid_block hx k with h | h
      · rw [Nat.add_mul, Nat.one_mul] at hb
        omega
      · exact h

theorem Chain.propagate {ι : Type}
    {q : ι → ℕ} {a b : ι} {t k x : ℕ}
    (hc : Chain q t a b)
    (hk : k ≤ t)
    (hx : ∀ i, x % q i < cut (q i))
    (ha : k * q a ≤ x) :
    k * q b ≤ x := by
  induction hc with
  | start => exact ha
  | @step i j prev hmono hgap ih =>
      exact gap_step hmono hk hgap (hx j) ih

theorem bands_exact {ι : Type} [Fintype ι]
    {N : ℕ} {q : ι → ℕ} {a b : ι}
    (hq : ∀ i, 0 < q i)
    (hl : ∀ i, q a ≤ q i)
    (hu : ∀ i, q i ≤ q b)
    (hc : Chain q (N / q a) a b) :
    bands N (q a) (q b) = insert 0 (lowerSieve N q) := by
  apply Finset.Subset.antisymm
  · exact bands_subset (hq a) hl hu
  · intro x hx
    obtain ⟨hn, hs⟩ := (mem_with_zero hq).mp hx
    let k := x / q a
    have hka : k * q a ≤ x :=
      Nat.div_mul_le_self x (q a)
    have hk : k ≤ N / q a :=
      (Nat.le_div_iff_mul_le (hq a)).mpr (le_trans hka hn)
    have hkb := hc.propagate hk hs hka
    have he : x % q a + k * q a = x := by
      dsimp [k]
      rw [Nat.mul_comm (x / q a)]
      exact Nat.mod_add_div x (q a)
    have hr := hs a
    unfold bands
    apply Finset.mem_biUnion.mpr
    refine ⟨k, Finset.mem_range.mpr (by omega), ?_⟩
    unfold band
    apply Finset.mem_Ico.mpr
    refine ⟨hkb, ?_⟩
    exact lt_min (by omega) (by omega)

theorem strip_exact {ι : Type} [Fintype ι]
    {N : ℕ} {q : ι → ℕ} {a b : ι}
    (hq : ∀ i, 0 < q i)
    (hl : ∀ i, q a ≤ q i)
    (hu : ∀ i, q i ≤ q b)
    (hc : Chain q (N / q a) a b) :
    weight N (q a) (q b) =
      (lowerSieve N q).card + 1 := by
  have he := congrArg Finset.card (bands_exact hq hl hu hc)
  rw [bands_card (hl b), card_with_zero] at he
  exact he

theorem strip_exact_endpoints {ι : Type} [Fintype ι]
    {N : ℕ} {q : ι → ℕ} {a b : ι}
    (hq : ∀ i, 0 < q i)
    (hl : ∀ i, q a ≤ q i)
    (hu : ∀ i, q i ≤ q b)
    (hgap : (N / q a) * (q b - q a) ≤ (q b - 1) / 2) :
    weight N (q a) (q b) =
      (lowerSieve N q).card + 1 := by
  apply strip_exact hq hl hu
  exact Chain.step Chain.start (hl b) hgap

/-! 8. Quadratic drift-loss summation. -/

def loss (D t : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (t + 1), k * D

theorem loss_succ (D t : ℕ) :
    loss D (t + 1) = loss D t + (t + 1) * D := by
  unfold loss
  exact Finset.sum_range_succ (fun k => k * D) (t + 1)

theorem twice_loss (D t : ℕ) :
    2 * loss D t = D * t * (t + 1) := by
  induction t with
  | zero => simp [loss]
  | succ t ih =>
      rw [loss_succ, Nat.mul_add, ih]
      ring

theorem loss_formula (D t : ℕ) :
    loss D t = D * t * (t + 1) / 2 := by
  rw [← twice_loss D t]
  omega

theorem full_blocks
    {m P N t : ℕ}
    (hmp : m ≤ P)
    (ht : t * m ≤ N) :
    t * cut m ≤
      (∑ k ∈ Finset.range t,
        (min (N + 1) (k * m + cut m) - k * P)) +
      (∑ k ∈ Finset.range t, k * (P - m)) := by
  rw [← Finset.sum_add_distrib]
  have h :
      (∑ _k ∈ Finset.range t, cut m) ≤
      ∑ k ∈ Finset.range t,
        ((min (N + 1) (k * m + cut m) - k * P) +
          k * (P - m)) := by
    apply Finset.sum_le_sum
    intro k hk
    have hkt := Finset.mem_range.mp hk
    have h₁ := Nat.mul_le_mul_right m
      (show k + 1 ≤ t by omega)
    rw [Nat.add_mul, Nat.one_mul] at h₁
    have h₂ := cut_le m
    have he : k * P = k * m + k * (P - m) := by
      rw [← Nat.mul_add, Nat.add_sub_of_le hmp]
    have hmin : k * m + cut m ≤ N + 1 := by
      omega
    rw [min_eq_right hmin]
    omega
  have hconst : ∀ n : ℕ,
      (∑ _k ∈ Finset.range n, cut m) = n * cut m := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, ih, Nat.succ_mul]
  rw [hconst t] at h
  exact h

/-- Contribution of the final partial interval block. -/
private theorem last_block
    {N r b c d e : ℕ}
    (he : r + b = N)
    (hp : e = b + d)
    (hc : 0 < c) :
    min r (c - 1) + 1 ≤
      (min (N + 1) (b + c) - e) + d := by
  have hr : min r (c - 1) ≤ r :=
    min_le_left _ _
  have hcut : min r (c - 1) ≤ c - 1 :=
    min_le_right _ _
  have hu :
      b + (min r (c - 1) + 1) ≤ min (N + 1) (b + c) := by
    apply le_min
    · omega
    · omega
  omega

theorem refined_lower {ι : Type} [Fintype ι]
    {N m P : ℕ} {q : ι → ℕ}
    (hm : 0 < m) (hmp : m ≤ P)
    (hl : ∀ i, m ≤ q i)
    (hu : ∀ i, q i ≤ P) :
    (N / m) * cut m + min (N % m) (cut m - 1) ≤
      (lowerSieve N q).card + loss (P - m) (N / m) := by
  have hs := strip_lower (N := N) hm hmp hl hu
  have hf := full_blocks (N := N) hmp
    (Nat.div_mul_le_self N m)
  have he : N % m + (N / m) * m = N := by
    rw [Nat.mul_comm (N / m)]
    exact Nat.mod_add_div N m
  have hp :
      (N / m) * P =
        (N / m) * m + (N / m) * (P - m) := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hmp]
  have hlast := last_block he hp (cut_pos hm)
  unfold weight at hs
  rw [Finset.sum_range_succ] at hs
  unfold loss
  rw [Finset.sum_range_succ]
  omega

/-- Unconditional half-density lower bound with quadratic spread loss. -/
theorem half_lower {ι : Type} [Fintype ι]
    {N m P : ℕ} {q : ι → ℕ}
    (hm : 0 < m) (hmp : m ≤ P)
    (hl : ∀ i, m ≤ q i)
    (hu : ∀ i, q i ≤ P) :
    N / 2 ≤ (lowerSieve N q).card +
      (P - m) * (N / m) * (N / m + 1) / 2 := by
  have h := refined_lower (N := N) hm hmp hl hu
  rw [loss_formula] at h
  have he : N % m + (N / m) * m = N := by
    rw [Nat.mul_comm (N / m)]
    exact Nat.mod_add_div N m
  have hr := Nat.mod_lt N hm
  have hc : m ≤ 2 * cut m := by
    unfold cut
    omega
  have ht := Nat.mul_le_mul_left (N / m) hc
  have hmul :
      (N / m) * (2 * cut m) =
        2 * ((N / m) * cut m) := by
    ring
  rw [hmul] at ht
  have hc' : m ≤ 2 * (cut m - 1) + 2 := by
    unfold cut
    omega
  have hr' : (N % m) / 2 ≤ min (N % m) (cut m - 1) := by
    apply le_min
    · omega
    · omega
  have hhalf :
      N / 2 ≤
        (N / m) * cut m + min (N % m) (cut m - 1) := by
    omega
  exact le_trans hhalf h

/-! 9. Closed boundary sharpness examples. -/

def little (N : ℕ) (s : Finset ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter
    (fun x => ∀ m ∈ s, x % m < cut m)

theorem parity_counterexample :
    (little 6 {2}).card = 3 ∧
    2 * (little 6 {2}).card < 7 := by
  decide +kernel

theorem no_unconditional_exactness :
    (little 6 {3, 5}).card = 2 ∧
    weight 6 3 5 = 2 ∧
    (little 6 {3, 5}).card + 1 ≠ weight 6 3 5 := by
  decide +kernel

theorem sharp_gap_counterexample :
    (3 / 3 : ℕ) * (7 - 3) = (7 - 1) / 2 + 1 ∧
    (little 3 {3, 7}).card = 2 ∧
    weight 3 3 7 = 2 := by
  decide +kernel

theorem intermediate_modulus_matters :
    (little 3 {3, 7}).card = 2 ∧
    (little 3 {3, 5, 7}).card = 1 := by
  decide +kernel

theorem prefix_criterion {m N : ℕ}
    (hm : 0 < m) (hodd : m % 2 = 1) :
    10 * ((m - 1) / 2) > N ↔ N + 6 ≤ 5 * m := by
  omega

theorem power_boundary :
    (31622 : ℕ) ^ 10 < 100000 ^ 9 ∧
    (100000 : ℕ) ^ 9 < 31623 ^ 10 := by
  decide +kernel

theorem threshold_arithmetic :
    (21471 : ℕ) ^ 9 ≤ 7919 ^ 10 ∧
    (7919 : ℕ) ^ 10 < 21472 ^ 9 := by
  decide +kernel

theorem factorial_counterexample :
    Nat.gcd 32041 (Nat.factorial 177) = 1 ∧
    32041 = 179 * 179 := by
  decide +kernel

/-! 10. Asymptotic close-primes density and eventual refutation. -/

theorem close_primes_density
    {N c : ℕ} {q : Idx → ℕ}
    (h : closePrimes N c q) :
    c * N ≤ 2 * c * (lowerSieve N q).card + N := by
  obtain ⟨⟨hp, hs, _⟩, _, he⟩ := h
  have hl : ∀ i, q 0 ≤ q i := by
    intro i
    exact hs.monotone (Fin.zero_le i)
  have hu : ∀ i, q i ≤ q 999 := by
    intro i
    apply hs.monotone
    change i.val ≤ 999
    have hi : i.val < 1000 := i.isLt
    omega
  have hb := half_lower (N := N)
    (hp 0).pos (hl 999) hl hu
  let D := (q 999 - q 0) * (N / q 0) * (N / q 0 + 1)
  change N / 2 ≤ (lowerSieve N q).card + D / 2 at hb
  change c * (1 + D) ≤ N at he
  have hh : N ≤ 2 * (lowerSieve N q).card + (1 + D) := by
    omega
  calc
    c * N ≤ c * (2 * (lowerSieve N q).card + (1 + D)) :=
      Nat.mul_le_mul_left c hh
    _ = 2 * c * (lowerSieve N q).card + c * (1 + D) := by
      ring
    _ ≤ 2 * c * (lowerSieve N q).card + N :=
      Nat.add_le_add (le_refl _) he

theorem close_primes_refute
    {N : ℕ} {q : Idx → ℕ}
    (hn : 0 < N) (h : closePrimes N 2 q) :
    N < 10 * (lowerSieve N q).card := by
  have hd := close_primes_density h
  omega

theorem not_eventual_green_44_proof
    (distribution :
      ∃ N₀ : ℕ, ∀ N ≥ N₀,
        ∃ q : Idx → ℕ, closePrimes N 2 q) :
    ¬ eventualGreen44 := by
  obtain ⟨B, hB⟩ := distribution
  rintro ⟨C, hC⟩
  let N := B + C + 1
  have hn : 0 < N := by
    dsimp [N]
    omega
  have hNB : B ≤ N := by
    dsimp [N]
    omega
  have hNC : C ≤ N := by
    dsimp [N]
    omega
  obtain ⟨q, hq⟩ := hB N hNB
  have hp := hq.1.1
  have hu := hC N hNC q
    (fun i => banned (q i)) hq.1
    (fun i => banned_card (hp i).pos)
  rw [sieve_fin_eq] at hu
  have hl := close_primes_refute hn hq
  change 10 * (lowerSieve N q).card ≤ N at hu
  exact (Nat.not_le_of_lt hl) hu

theorem explicit_witness_100000_proof :
    ∃ (q : Fin 1000 → ℕ) (A : (i : Fin 1000) → Finset (ZMod (q i))),
      (∀ i, (q i).Prime) ∧
      StrictMono q ∧
      (q 999) ^ 10 < 100000 ^ 9 ∧
      (∀ i, (A i).card = (q i) / 2) ∧
      (Finset.Icc 1 100000).filter (fun x => ∀ i, (x : ZMod (q i)) ∉ A i) =
        Finset.Icc 1 10005 := by
  refine ⟨p, fun i => banned (p i), p_prime, p_strict, p_power,
    fun i => banned_card (p_pos i), ?_⟩
  rw [sieve_fin_eq]
  exact exact_survivors

theorem half_density_lower_bound_proof
    {ι : Type} [Fintype ι]
    (N m P : ℕ) (q : ι → ℕ)
    (hm : 0 < m) (hmp : m ≤ P)
    (hl : ∀ i, m ≤ q i)
    (hu : ∀ i, q i ≤ P) :
    N / 2 ≤ ((Finset.Icc 1 N).filter (fun x => ∀ i, x % q i < (q i + 1) / 2)).card +
      (P - m) * (N / m) * (N / m + 1) / 2 := by
  have hq : ∀ i, 0 < q i := fun i => lt_of_lt_of_le hm (hl i)
  have heq : (Finset.Icc 1 N).filter (fun x => ∀ i, x % q i < (q i + 1) / 2) =
      lowerSieve N q := by
    ext x
    rw [Finset.mem_filter, Finset.mem_Icc, mem_lowerSieve hq]
    simp only [cut]
    tauto
  rw [heq]
  exact half_lower hm hmp hl hu

end Green44
