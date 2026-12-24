module

public import IntegralBoxUniqueness.Defs
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open Finset

namespace IntegralBoxUniqueness

theorem ordered_pair_unique
    (a b c d : ℕ)
    (hab : a ≤ b)
    (hcd : c ≤ d)
    (hp : a * b = c * d)
    (hs : a + b = c + d) :
    a = c ∧ b = d := by
  have hp' : (a : ℤ) * b = (c : ℤ) * d := by
    exact_mod_cast hp
  have hs' : (a : ℤ) + b = (c : ℤ) + d := by
    exact_mod_cast hs
  have hz :
      ((a : ℤ) - c) * ((a : ℤ) - d) = 0 := by
    calc
      _ = (a : ℤ) * a + (c : ℤ) * d -
          (a : ℤ) * ((c : ℤ) + d) := by ring
      _ = 0 := by
        rw [← hp', ← hs']
        ring
  rcases mul_eq_zero.mp hz with h | h <;> omega

lemma area_two {n : ℕ} (d : SideTuple n 2) :
    halfSurfaceArea d = (d 0 : ℕ) + (d 1 : ℕ) := by
  have h0 :
      (Finset.univ : Finset (Fin 2)).erase 0 = {1} :=
    by decide
  have h1 :
      (Finset.univ : Finset (Fin 2)).erase 1 = {0} :=
    by decide
  unfold halfSurfaceArea
  rw [Fin.sum_univ_two, h0, h1]
  simp only [Finset.prod_singleton]
  exact Nat.add_comm _ _

theorem minimum_surface_box_unique_two_proof
    (n : ℕ) (hn : 1 ≤ n) :
    ∃! d : SideTuple n 2, IsMinimizer d := by
  classical
  let w : SideTuple n 2 :=
    fun i =>
      if i = 0 then
        ⟨1, by omega⟩
      else
        ⟨n, by omega⟩
  have hw : IsAdmissible w := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      have hi : i = 0 ∨ i = 1 := by omega
      rcases hi with rfl | rfl
      · exact Nat.zero_lt_one
      · exact hn
    · intro i j hij
      have hi : i = 0 ∨ i = 1 := by omega
      have hj : j = 0 ∨ j = 1 := by omega
      rcases hi with rfl | rfl <;>
        rcases hj with rfl | rfl
      · exact le_rfl
      · change 1 ≤ n
        exact hn
      · exact absurd hij (by decide)
      · exact le_rfl
    · rw [Fin.prod_univ_two]
      change 1 * n = n
      exact one_mul n
  let s : Finset (SideTuple n 2) :=
    Finset.univ.filter (fun d => IsAdmissible d)
  have hs : s.Nonempty :=
    ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
  obtain ⟨d, hd, hmin⟩ :=
    Finset.exists_min_image s
      (fun x : SideTuple n 2 => halfSurfaceArea x) hs
  have hd' : IsMinimizer d := by
    refine ⟨(Finset.mem_filter.mp hd).2, ?_⟩
    intro e he
    exact hmin e
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
  refine ⟨d, hd', ?_⟩
  intro e he
  have harea :=
    le_antisymm (he.2 d hd'.1) (hd'.2 e he.1)
  rw [area_two, area_two] at harea
  have hprod := he.1.2.2.trans hd'.1.2.2.symm
  rw [Fin.prod_univ_two, Fin.prod_univ_two] at hprod
  have he01 : (e 0 : ℕ) ≤ (e 1 : ℕ) :=
    he.1.2.1 (show (0 : Fin 2) ≤ 1 by decide)
  have hd01 : (d 0 : ℕ) ≤ (d 1 : ℕ) :=
    hd'.1.2.1 (show (0 : Fin 2) ≤ 1 by decide)
  obtain ⟨h0, h1⟩ :=
    ordered_pair_unique _ _ _ _ he01 hd01 hprod harea
  funext i
  apply Fin.ext
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · exact h0
  · exact h1

def area3 (x y z : ℕ) : ℕ :=
  x * y + x * z + y * z

lemma sum_fin_three (f : Fin 3 → ℕ) :
    (∑ i, f i) = f 0 + (f 1 + f 2) := by
  exact (Fin.sum_univ_succ f).trans
    (congrArg (fun t : ℕ => f 0 + t)
      (Fin.sum_univ_two (fun i : Fin 2 => f i.succ)))

lemma prod_fin_three (f : Fin 3 → ℕ) :
    (∏ i, f i) = f 0 * f 1 * f 2 := by
  rw [mul_assoc]
  exact (Fin.prod_univ_succ f).trans
    (congrArg (fun t : ℕ => f 0 * t)
      (Fin.prod_univ_two (fun i : Fin 2 => f i.succ)))

lemma area_three {n : ℕ} (d : SideTuple n 3) :
    halfSurfaceArea d =
      area3 (d 0 : ℕ) (d 1 : ℕ) (d 2 : ℕ) := by
  have h0 :
      (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} :=
    by decide
  have h1 :
      (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} :=
    by decide
  have h2 :
      (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} :=
    by decide
  have hp (i j : Fin 3) (h : i ≠ j) :
      (∏ l ∈ ({i, j} : Finset (Fin 3)), (d l : ℕ)) =
        (d i : ℕ) * (d j : ℕ) := by
    have hn : i ∉ ({j} : Finset (Fin 3)) := by
      simpa only [Finset.mem_singleton] using h
    rw [Finset.prod_insert hn, Finset.prod_singleton]
  unfold halfSurfaceArea
  rw [sum_fin_three, h0, h1, h2,
    hp 1 2 (by decide),
    hp 0 2 (by decide),
    hp 0 1 (by decide)]
  unfold area3
  ring

lemma volume_three {n : ℕ} (d : SideTuple n 3)
    (hd : IsAdmissible d) :
    (d 0 : ℕ) * (d 1 : ℕ) * (d 2 : ℕ) = n := by
  have hv := hd.2.2
  rw [prod_fin_three] at hv
  exact hv

theorem exchange_identity_one (a b c d : ℤ) :
    a * b + c * d - (a * d + b * c) =
      (c - a) * (d - b) := by
  ring

theorem exchange_identity_two (a b c d : ℤ) :
    a * c + b * d - (a * d + b * c) =
      (b - a) * (d - c) := by
  ring

theorem exchange_strict
    (a b c d : ℤ)
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    a * d + b * c < a * b + c * d ∧
    a * d + b * c < a * c + b * d := by
  constructor
  · apply sub_pos.mp
    rw [exchange_identity_one]
    exact mul_pos
      (sub_pos.mpr (lt_trans hab hbc))
      (sub_pos.mpr (lt_trans hbc hcd))
  · apply sub_pos.mp
    rw [exchange_identity_two]
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr hcd)

lemma quadratic_amgm (e f : ℕ) :
    4 * e * f ≤ (e + f) ^ 2 := by
  rcases le_total e f with h | h
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    calc
      4 * e * (e + t)
          ≤ 4 * e * (e + t) + t ^ 2 :=
        Nat.le_add_right _ _
      _ = (e + (e + t)) ^ 2 := by ring
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    calc
      4 * (f + t) * f
          ≤ 4 * (f + t) * f + t ^ 2 :=
        Nat.le_add_right _ _
      _ = (f + t + f) ^ 2 := by ring

theorem divisor_cut
    (n H d e f : ℕ)
    (hv : d * e * f = n)
    (ha : area3 d e f ≤ H) :
    n ≤ H * d ∧
    4 * n * d ^ 3 ≤ (H * d - n) ^ 2 := by
  have h₁ : n + d ^ 2 * (e + f) ≤ H * d := by
    calc
      _ = area3 d e f * d := by
        rw [← hv]
        unfold area3
        ring
      _ ≤ _ := Nat.mul_le_mul_right d ha
  have h₂ : d ^ 2 * (e + f) ≤ H * d - n := by
    omega
  refine ⟨by omega, ?_⟩
  calc
    4 * n * d ^ 3 = d ^ 4 * (4 * e * f) := by
      rw [← hv]
      ring
    _ ≤ d ^ 4 * (e + f) ^ 2 :=
      Nat.mul_le_mul_left _ (quadratic_amgm e f)
    _ = (d ^ 2 * (e + f)) ^ 2 := by ring
    _ ≤ (H * d - n) ^ 2 := by
      simpa only [pow_two] using Nat.mul_le_mul h₂ h₂

def trial (p : ℕ) : ℕ → ℕ → Bool
  | 0 => fun a => decide (p % a ≠ 0)
  | k + 1 => fun a =>
      trial p k a && trial p k (a + 2 ^ k)

theorem trial_sound (p k : ℕ) :
    ∀ a m : ℕ,
      trial p k a = true →
      a ≤ m →
      m < a + 2 ^ k →
      p % m ≠ 0 := by
  induction k with
  | zero =>
      intro a m ht hlo hhi
      simp only [pow_zero] at hhi
      have hm : m = a := by omega
      subst m
      change decide (p % a ≠ 0) = true at ht
      exact of_decide_eq_true ht
  | succ k ih =>
      intro a m ht hlo hhi
      simp only [trial, Bool.and_eq_true] at ht
      rw [pow_succ] at hhi
      by_cases h : m < a + 2 ^ k
      · exact ih a m ht.1 hlo h
      · exact ih (a + 2 ^ k) m ht.2
          (by omega) (by omega)

theorem prime_by_trial
    (p k : ℕ)
    (hp : 2 ≤ p)
    (hsize : p < (2 + 2 ^ k) * (2 + 2 ^ k))
    (ht : trial p k 2 = true) :
    Nat.Prime p := by
  have hlarge (m : ℕ) (hm : 2 ≤ m) (hd : m ∣ p) :
      2 + 2 ^ k ≤ m := by
    by_contra h
    have hlt : m < 2 + 2 ^ k := by omega
    exact trial_sound p k 2 m ht hm hlt
      (Nat.mod_eq_zero_of_dvd hd)
  refine Nat.prime_def_lt.mpr ⟨hp, ?_⟩
  intro m hmp hd
  by_contra hm1
  have hm0 : m ≠ 0 := by
    intro h
    subst m
    have hp0 : p = 0 := by
      simpa using hd
    omega
  have hm : 2 ≤ m := by omega
  have hmLarge := hlarge m hm hd
  obtain ⟨q, hq⟩ := hd
  have hq2 : 2 ≤ q := by
    by_contra h
    have hcases : q = 0 ∨ q = 1 := by omega
    rcases hcases with rfl | rfl
    · rw [mul_zero] at hq
      omega
    · rw [mul_one] at hq
      omega
  have hqd : q ∣ p :=
    ⟨m, hq.trans (Nat.mul_comm m q)⟩
  have hqLarge := hlarge q hq2 hqd
  have hbound :
      (2 + 2 ^ k) * (2 + 2 ^ k) ≤ p := by
    calc
      _ ≤ m * q := Nat.mul_le_mul hmLarge hqLarge
      _ = p := hq.symm
  exact (not_le_of_gt hsize) hbound

def factors : List ℕ :=
  [4027, 6397, 8101,
   93861839, 154582871, 197475821,
   1829498161, 2905031119, 3678506239]

theorem prime_1 : Nat.Prime 4027 := by norm_num

theorem prime_2 : Nat.Prime 6397 := by norm_num

theorem prime_3 : Nat.Prime 8101 := by norm_num

theorem prime_4 : Nat.Prime 93861839 := by norm_num

theorem prime_5 : Nat.Prime 154582871 := by norm_num

theorem prime_6 : Nat.Prime 197475821 := by norm_num

theorem prime_7 : Nat.Prime 1829498161 := by norm_num

theorem prime_8 : Nat.Prime 2905031119 := by norm_num

theorem prime_9 : Nat.Prime 3678506239 := by norm_num

theorem factors_prime :
    ∀ p ∈ factors, Nat.Prime p := by
  intro p hp
  simp only [factors, List.mem_cons,
    List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  · exact prime_1
  · exact prime_2
  · exact prime_3
  · exact prime_4
  · exact prime_5
  · exact prime_6
  · exact prime_7
  · exact prime_8
  · exact prime_9

def inspect (test : ℕ → Bool) : List ℕ → ℕ → Bool
  | [], a => test a
  | p :: ps, a =>
      inspect test ps a && inspect test ps (a * p)

theorem inspect_sound
    (test : ℕ → Bool) (ps : List ℕ) :
    (∀ p ∈ ps, Nat.Prime p) →
    ∀ a d : ℕ,
      inspect test ps a = true →
      d ∣ ps.prod →
      test (a * d) = true := by
  induction ps with
  | nil =>
      intro _ a d ht hd
      have hd1 : d = 1 :=
        Nat.eq_one_of_dvd_one
          (by simpa only [List.prod_nil] using hd)
      subst d
      simpa only [inspect, mul_one] using ht
  | cons p ps ih =>
      intro hprime a d ht hd
      have hp : Nat.Prime p :=
        hprime p (by simp)
      have hps : ∀ q ∈ ps, Nat.Prime q := by
        intro q hq
        exact hprime q (List.mem_cons_of_mem p hq)
      simp only [inspect, Bool.and_eq_true] at ht
      rw [List.prod_cons] at hd
      obtain ⟨e, he⟩ := hd
      have hpde : p ∣ d * e :=
        ⟨ps.prod, he.symm⟩
      rcases hp.dvd_mul.mp hpde with hpd | hpe
      · obtain ⟨b, hb⟩ := hpd
        subst d
        rw [mul_assoc p b e] at he
        have hrest : ps.prod = b * e :=
          Nat.eq_of_mul_eq_mul_left hp.pos he
        rw [← mul_assoc a p b]
        exact ih hps (a * p) b ht.2 ⟨e, hrest⟩
      · obtain ⟨b, hb⟩ := hpe
        subst e
        rw [mul_left_comm d p b] at he
        have hrest : ps.prod = d * b :=
          Nat.eq_of_mul_eq_mul_left hp.pos he
        exact ih hps a d ht.1 ⟨b, hrest⟩

abbrev N : ℕ := witnessVolume

abbrev H : ℕ := witnessMinHalfSurface

def u₁ : ℕ := 2208912333333881079941
def u₂ : ℕ := 2289889341160361544563
def u₃ : ℕ := 2311118723759292762857

def v₁ : ℕ := 2208700892258189993837
def v₂ : ℕ := 2291036342632678471331
def v₃ : ℕ := 2310182802962181785873

theorem N_pos : 1 ≤ N := by
  decide +kernel

theorem factorization : factors.prod = N := by
  decide +kernel

theorem factors_distinct : factors.Nodup := by
  decide +kernel

theorem U_volume : u₁ * u₂ * u₃ = N := by
  decide +kernel

theorem V_volume : v₁ * v₂ * v₃ = N := by
  decide +kernel

theorem U_area : area3 u₁ u₂ u₃ = H := by
  decide +kernel

theorem V_area : area3 v₁ v₂ v₃ = H := by
  decide +kernel

theorem matrix_certificate :
    93861839 * 8101 * 2905031119 = u₁ ∧
    3678506239 * 154582871 * 4027 = u₂ ∧
    6397 * 1829498161 * 197475821 = u₃ ∧
    93861839 * 3678506239 * 6397 = v₁ ∧
    8101 * 154582871 * 1829498161 = v₂ ∧
    2905031119 * 4027 * 197475821 = v₃ := by
  decide +kernel

def candidates : List ℕ :=
  [u₁, u₂, u₃, v₁, v₂, v₃]

def checkDivisor (d : ℕ) : Bool :=
  if N ≤ H * d ∧
      4 * N * d ^ 3 ≤ (H * d - N) ^ 2 then
    decide (d ∈ candidates)
  else
    true

theorem certificate_512 :
    inspect checkDivisor factors 1 = true := by
  decide +kernel

theorem candidate_of_cut
    (d : ℕ)
    (hd : d ∣ N)
    (hw : N ≤ H * d ∧
      4 * N * d ^ 3 ≤ (H * d - N) ^ 2) :
    d ∈ candidates := by
  have hd' : d ∣ factors.prod := by
    rw [factorization]
    exact hd
  have ht :=
    inspect_sound checkDivisor factors
      factors_prime 1 d certificate_512 hd'
  rw [one_mul] at ht
  unfold checkDivisor at ht
  split at ht
  · exact of_decide_eq_true ht
  · rename_i h
    exact False.elim (h hw)

theorem candidate_of_competitor
    (x y z : ℕ)
    (hv : x * y * z = N)
    (ha : area3 x y z ≤ H) :
    x ∈ candidates := by
  apply candidate_of_cut
  · refine ⟨y * z, ?_⟩
    exact hv.symm.trans (Nat.mul_assoc x y z)
  · exact divisor_cut N H x y z hv ha

def checkTriple (x y z : ℕ) : Bool :=
  decide
    (x * y * z = N →
      area3 x y z = H ∧
      (x ≤ y → y ≤ z →
        ((x = u₁ ∧ y = u₂ ∧ z = u₃) ∨
         (x = v₁ ∧ y = v₂ ∧ z = v₃))))

theorem certificate_216 :
    candidates.all (fun x =>
      candidates.all (fun y =>
        candidates.all (fun z =>
          checkTriple x y z))) = true := by
  decide +kernel

theorem classify_three
    (x y z : ℕ)
    (hv : x * y * z = N)
    (ha : area3 x y z ≤ H) :
    area3 x y z = H ∧
    (x ≤ y → y ≤ z →
      ((x = u₁ ∧ y = u₂ ∧ z = u₃) ∨
       (x = v₁ ∧ y = v₂ ∧ z = v₃))) := by
  have hx : x ∈ candidates :=
    candidate_of_competitor x y z hv ha
  have hy : y ∈ candidates := by
    apply candidate_of_competitor y x z
    · rw [mul_comm y x]
      exact hv
    · have he : area3 y x z = area3 x y z := by
        unfold area3
        ring
      rw [he]
      exact ha
  have hz : z ∈ candidates := by
    apply candidate_of_competitor z x y
    · calc
        z * x * y = x * y * z := by ring
        _ = N := hv
    · have he : area3 z x y = area3 x y z := by
        unfold area3
        ring
      rw [he]
      exact ha
  have hc₁ := List.all_eq_true.mp certificate_216 x hx
  have hc₂ := List.all_eq_true.mp hc₁ y hy
  have ht : checkTriple x y z = true :=
    List.all_eq_true.mp hc₂ z hz
  unfold checkTriple at ht
  have hresult :
      x * y * z = N →
        area3 x y z = H ∧
        (x ≤ y → y ≤ z →
          ((x = u₁ ∧ y = u₂ ∧ z = u₃) ∨
           (x = v₁ ∧ y = v₂ ∧ z = v₃))) :=
    of_decide_eq_true ht
  exact hresult hv

theorem global_lower_bound
    (x y z : ℕ)
    (hv : x * y * z = N) :
    H ≤ area3 x y z := by
  rcases le_total H (area3 x y z) with h | h
  · exact h
  · exact le_of_eq (classify_three x y z hv h).1.symm

def U : SideTuple N 3 :=
  fun i =>
    if i = 0 then
      ⟨u₁, by decide +kernel⟩
    else if i = 1 then
      ⟨u₂, by decide +kernel⟩
    else
      ⟨u₃, by decide +kernel⟩

def V : SideTuple N 3 :=
  fun i =>
    if i = 0 then
      ⟨v₁, by decide +kernel⟩
    else if i = 1 then
      ⟨v₂, by decide +kernel⟩
    else
      ⟨v₃, by decide +kernel⟩

theorem U_admissible : IsAdmissible U := by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · have h :
        ∀ a b : Fin 3, a ≤ b → U a ≤ U b := by
      decide +kernel
    intro i j hij
    exact h i j hij
  · rw [prod_fin_three]
    change u₁ * u₂ * u₃ = N
    exact U_volume

theorem V_admissible : IsAdmissible V := by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · have h :
        ∀ a b : Fin 3, a ≤ b → V a ≤ V b := by
      decide +kernel
    intro i j hij
    exact h i j hij
  · rw [prod_fin_three]
    change v₁ * v₂ * v₃ = N
    exact V_volume

theorem U_halfSurfaceArea :
    halfSurfaceArea U = H := by
  rw [area_three]
  change area3 u₁ u₂ u₃ = H
  exact U_area

theorem V_halfSurfaceArea :
    halfSurfaceArea V = H := by
  rw [area_three]
  change area3 v₁ v₂ v₃ = H
  exact V_area

theorem U_ne_V : U ≠ V := by
  intro h
  have h0 :=
    congrArg (fun d : SideTuple N 3 => (d 0 : ℕ)) h
  change u₁ = v₁ at h0
  exact (by decide +kernel : u₁ ≠ v₁) h0

theorem official_lower_bound
    (d : SideTuple N 3)
    (hd : IsAdmissible d) :
    H ≤ halfSurfaceArea d := by
  rw [area_three]
  exact global_lower_bound
    (d 0 : ℕ) (d 1 : ℕ) (d 2 : ℕ)
    (volume_three d hd)

theorem U_minimizer : IsMinimizer U := by
  refine ⟨U_admissible, ?_⟩
  intro d hd
  rw [U_halfSurfaceArea]
  exact official_lower_bound d hd

theorem V_minimizer : IsMinimizer V := by
  refine ⟨V_admissible, ?_⟩
  intro d hd
  rw [V_halfSurfaceArea]
  exact official_lower_bound d hd

lemma sideTuple_ext_three {n : ℕ}
    (d e : SideTuple n 3)
    (h0 : (d 0 : ℕ) = (e 0 : ℕ))
    (h1 : (d 1 : ℕ) = (e 1 : ℕ))
    (h2 : (d 2 : ℕ) = (e 2 : ℕ)) :
    d = e := by
  funext i
  apply Fin.ext
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2

theorem minimizers_exactly_two
    (d : SideTuple N 3) :
    IsMinimizer d ↔ d = U ∨ d = V := by
  constructor
  · intro hd
    have hle := hd.2 U U_admissible
    rw [U_halfSurfaceArea, area_three] at hle
    have h01 : (d 0 : ℕ) ≤ (d 1 : ℕ) :=
      hd.1.2.1 (show (0 : Fin 3) ≤ 1 by decide)
    have h12 : (d 1 : ℕ) ≤ (d 2 : ℕ) :=
      hd.1.2.1 (show (1 : Fin 3) ≤ 2 by decide)
    have hc :=
      (classify_three
        (d 0 : ℕ) (d 1 : ℕ) (d 2 : ℕ)
        (volume_three d hd.1) hle).2 h01 h12
    rcases hc with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · left
      exact sideTuple_ext_three d U h0 h1 h2
    · right
      exact sideTuple_ext_three d V h0 h1 h2
  · rintro (rfl | rfl)
    · exact U_minimizer
    · exact V_minimizer

theorem counterexample_three :
    ¬ (∃! d : SideTuple N 3, IsMinimizer d) := by
  rintro ⟨d, _, hu⟩
  exact U_ne_V
    ((hu U U_minimizer).trans (hu V V_minimizer).symm)

theorem minimum_surface_box_not_unique_proof :
    ¬ (∀ n : ℕ, 1 ≤ n →
       ∀ k : ℕ, 2 ≤ k →
       ∃! d : SideTuple n k, IsMinimizer d) := by
  intro h
  exact counterexample_three (h N N_pos 3 (by decide))

def surface : List ℕ → ℕ
  | [] => 0
  | x :: xs => xs.prod + x * surface xs

def Lower (k n A : ℕ) : Prop :=
  ∀ xs : List ℕ,
    xs.length = k →
    xs.prod = n →
    A ≤ surface xs

theorem surface_three (x y z : ℕ) :
    surface [x, y, z] = area3 x y z := by
  simp [surface, area3]; ring

theorem surface_append_one
    (xs : List ℕ) (p : ℕ) :
    surface (xs ++ [p]) =
      xs.prod + p * surface xs := by
  induction xs with
  | nil =>
      simp [surface]
  | cons a xs ih =>
      simp only [List.cons_append, surface,
        List.prod_cons, List.prod_append,
        List.prod_nil, ih]
      ring

theorem equal_surface_extension
    (xs ys : List ℕ) (p : ℕ)
    (hv : xs.prod = ys.prod)
    (ha : surface xs = surface ys) :
    surface (xs ++ [p]) = surface (ys ++ [p]) := by
  rw [surface_append_one, surface_append_one, hv, ha]

theorem lower_three : Lower 3 N H := by
  intro xs hl hv
  cases xs with
  | nil => simp at hl
  | cons x xs =>
      cases xs with
      | nil => simp at hl
      | cons y xs =>
          cases xs with
          | nil => simp at hl
          | cons z xs =>
              cases xs with
              | nil =>
                  rw [surface_three]
                  apply global_lower_bound
                  simpa only [List.prod_cons, List.prod_nil,
                    mul_one, mul_assoc] using hv
              | cons w ws =>
                  simp only [List.length_cons] at hl
                  omega

theorem expose_prime
    (p : ℕ) (hp : Nat.Prime p)
    (xs : List ℕ) (hd : p ∣ xs.prod) :
    ∃ t : ℕ, ∃ ys : List ℕ,
      xs.length = ys.length + 1 ∧
      xs.prod = (p * t) * ys.prod ∧
      surface xs = ys.prod + p * t * surface ys := by
  induction xs with
  | nil =>
      have h1 : p = 1 :=
        Nat.eq_one_of_dvd_one
          (by simpa only [List.prod_nil] using hd)
      exact False.elim (hp.ne_one h1)
  | cons x xs ih =>
      rw [List.prod_cons] at hd
      rcases hp.dvd_mul.mp hd with hx | hxs
      · obtain ⟨t, ht⟩ := hx
        subst x
        refine ⟨t, xs, ?_, ?_, ?_⟩
        · exact List.length_cons
        · rw [List.prod_cons]
        · rfl
      · obtain ⟨t, ys, hl, hv, ha⟩ := ih hxs
        refine ⟨t, x :: ys, ?_, ?_, ?_⟩
        · simp only [List.length_cons, hl]
        · simp only [List.prod_cons, hv]
          ring
        · simp only [surface, List.prod_cons, hv, ha]
          ring

theorem lift_exchange
    (p t e : ℕ)
    (ht : 1 ≤ t)
    (he : e ≤ p) :
    t * e + p ≤ e + p * t := by
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le ht
  rw [hu]
  calc
    (1 + u) * e + p = e + p + u * e := by ring
    _ ≤ e + p + u * p :=
      Nat.add_le_add le_rfl (Nat.mul_le_mul_left u he)
    _ = e + p * (1 + u) := by ring

theorem lower_lift
    {k n A p : ℕ}
    (hk : 1 ≤ k)
    (hn : 1 ≤ n)
    (hp : Nat.Prime p)
    (hpn : n < p)
    (hbase : Lower k n A) :
    Lower (k + 1) (n * p) (n + p * A) := by
  intro xs hl hv
  have hd : p ∣ xs.prod := by
    rw [hv]
    exact ⟨n, Nat.mul_comm n p⟩
  obtain ⟨t, ys, hlen, hvol, harea⟩ :=
    expose_prime p hp xs hd
  have len : ys.length = k := by omega
  have hcancel : p * n = p * (t * ys.prod) := by
    calc
      p * n = n * p := Nat.mul_comm _ _
      _ = xs.prod := hv.symm
      _ = (p * t) * ys.prod := hvol
      _ = p * (t * ys.prod) := Nat.mul_assoc _ _ _
  have hn' : n = t * ys.prod :=
    Nat.eq_of_mul_eq_mul_left hp.pos hcancel
  have ht : 1 ≤ t := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h, zero_mul] at hn'
    omega
  cases ys with
  | nil =>
      simp only [List.length_nil] at len
      omega
  | cons e es =>
      rw [List.prod_cons] at hn'
      have he : e ≤ p := by
        have hed : e ∣ n := by
          refine ⟨t * es.prod, ?_⟩
          rw [hn']
          ring
        exact le_trans (Nat.le_of_dvd hn hed)
          (Nat.le_of_lt hpn)
      have hlen' : ((t * e) :: es).length = k := by
        simpa only [List.length_cons] using len
      have hvol' : ((t * e) :: es).prod = n := by
        rw [List.prod_cons, hn']
        ring
      have hcomp :
          A ≤ es.prod + (t * e) * surface es := by
        have h := hbase ((t * e) :: es) hlen' hvol'
        simpa only [surface] using h
      rw [harea, List.prod_cons, surface]
      calc
        n + p * A
            ≤ n + p * (es.prod + t * e * surface es) :=
          Nat.add_le_add le_rfl
            (Nat.mul_le_mul_left p hcomp)
        _ = (t * e + p) * es.prod +
            p * t * e * surface es := by
          rw [hn']
          ring
        _ ≤ (e + p * t) * es.prod +
            p * t * e * surface es :=
          Nat.add_le_add
            (Nat.mul_le_mul_right es.prod
              (lift_exchange p t e ht he))
            le_rfl
        _ = e * es.prod +
            p * t * (es.prod + e * surface es) := by
          ring

def edges {n k : ℕ} (d : SideTuple n k) : List ℕ :=
  List.ofFn (fun i => (d i : ℕ))

theorem prod_ofFn_nat {k : ℕ} (f : Fin k → ℕ) :
    (List.ofFn f).prod = ∏ i, f i := by
  induction k with
  | zero =>
      simp
  | succ k ih =>
      rw [List.ofFn_succ, List.prod_cons,
        Fin.prod_univ_succ, ih]

theorem surface_ofFn {k : ℕ}
    (f : Fin k → ℕ) (hf : ∀ i, 0 < f i) :
    surface (List.ofFn f) =
      ∑ i, (∏ j, f j) / f i := by
  induction k with
  | zero =>
      simp [surface]
  | succ k ih =>
      have hprod :
          (∏ j : Fin (k + 1), f j) =
            f 0 * (∏ j : Fin k, f j.succ) :=
        Fin.prod_univ_succ f
      rw [List.ofFn_succ, surface, prod_ofFn_nat,
        ih (fun i : Fin k => f i.succ)
          (fun i => hf i.succ),
        Fin.sum_univ_succ, hprod,
        Nat.mul_div_cancel_left _ (hf 0),
        Finset.mul_sum]
      apply congrArg
        (fun x : ℕ => (∏ i : Fin k, f i.succ) + x)
      apply Finset.sum_congr rfl
      intro i hi
      have hdiv :
          f i.succ ∣ ∏ j : Fin k, f j.succ :=
        Finset.dvd_prod_of_mem
          (fun j : Fin k => f j.succ) hi
      exact (Nat.mul_div_assoc (f 0) hdiv).symm

theorem edges_surface {n k : ℕ}
    (d : SideTuple n k)
    (hd : ∀ i, 0 < (d i : ℕ)) :
    surface (edges d) = halfSurfaceArea d := by
  unfold edges halfSurfaceArea
  rw [surface_ofFn _ hd]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.mul_prod_erase
    Finset.univ (fun j => (d j : ℕ)) hi]
  exact Nat.mul_div_cancel_left _ (hd i)

theorem edges_volume {n k : ℕ}
    (d : SideTuple n k) :
    (edges d).prod = ∏ i, (d i : ℕ) :=
  prod_ofFn_nat (fun i => (d i : ℕ))

def Realizes {n k : ℕ}
    (d : SideTuple n k) (A : ℕ) : Prop :=
  IsAdmissible d ∧ surface (edges d) = A

def Collision (n k : ℕ) : Prop :=
  ∃ A : ℕ, Lower k n A ∧
    ∃ d e : SideTuple n k,
      Realizes d A ∧ Realizes e A ∧ d ≠ e

theorem realizes_minimum
    {n k A : ℕ} {d : SideTuple n k}
    (hl : Lower k n A)
    (hd : Realizes d A) :
    IsMinimizer d := by
  refine ⟨hd.1, ?_⟩
  intro e he
  rw [← edges_surface d hd.1.1,
    ← edges_surface e he.1, hd.2]
  apply hl
  · simp [edges]
  · rw [edges_volume]
    exact he.2.2

theorem collision_not_unique
    {n k : ℕ} (hc : Collision n k) :
    ¬ (∃! d : SideTuple n k, IsMinimizer d) := by
  obtain ⟨A, hl, d, e, hd, he, hne⟩ := hc
  rintro ⟨w, _, hw⟩
  exact hne
    ((hw d (realizes_minimum hl hd)).trans
      (hw e (realizes_minimum hl he)).symm)

theorem base_collision : Collision N 3 := by
  refine ⟨H, lower_three, U, V, ?_, ?_, U_ne_V⟩
  · exact ⟨U_admissible,
      (edges_surface U U_admissible.1).trans
        U_halfSurfaceArea⟩
  · exact ⟨V_admissible,
      (edges_surface V V_admissible.1).trans
        V_halfSurfaceArea⟩

def extend {n k : ℕ}
    (d : SideTuple n k)
    (p : ℕ) (hn : 1 ≤ n) (hpn : n < p) :
    SideTuple (n * p) (k + 1) :=
  fun i =>
    if h : i.val < k then
      ⟨(d ⟨i.val, h⟩).val, by
        have h₁ := (d ⟨i.val, h⟩).isLt
        have h₂ : n ≤ n * p :=
          Nat.le_mul_of_pos_right n (by omega)
        omega⟩
    else
      ⟨p, by
        have h₁ : p ≤ n * p :=
          Nat.le_mul_of_pos_left p hn
        omega⟩

lemma extend_val_lt {n k : ℕ}
    (d : SideTuple n k)
    (p : ℕ) (hn : 1 ≤ n) (hpn : n < p)
    (i : Fin (k + 1)) (hi : i.val < k) :
    (extend d p hn hpn i).val =
      (d ⟨i.val, hi⟩).val := by
  simp [extend, hi]

lemma extend_val_ge {n k : ℕ}
    (d : SideTuple n k)
    (p : ℕ) (hn : 1 ≤ n) (hpn : n < p)
    (i : Fin (k + 1)) (hi : k ≤ i.val) :
    (extend d p hn hpn i).val = p := by
  have h : ¬ i.val < k := Nat.not_lt.mpr hi
  simp [extend, h]

lemma ofFn_last {k : ℕ}
    (f : Fin (k + 1) → ℕ) :
    List.ofFn f =
      List.ofFn (fun i : Fin k => f i.castSucc) ++
        [f (Fin.last k)] := by
  induction k with
  | zero =>
      simp only [List.ofFn_succ, List.ofFn_zero,
        List.nil_append]; rfl
  | succ k ih =>
      conv_rhs => rw [List.ofFn_succ]
      rw [List.ofFn_succ,
        ih (fun i : Fin (k + 1) => f i.succ)]; rfl

theorem edges_extend {n k : ℕ}
    (d : SideTuple n k)
    (p : ℕ) (hn : 1 ≤ n) (hpn : n < p) :
    edges (extend d p hn hpn) = edges d ++ [p] := by
  unfold edges
  rw [ofFn_last]
  have hfirst :
      (fun i : Fin k =>
        (extend d p hn hpn i.castSucc : ℕ)) =
      (fun i : Fin k => (d i : ℕ)) := by
    funext i
    exact extend_val_lt d p hn hpn i.castSucc i.isLt
  have hlast :
      (extend d p hn hpn (Fin.last k) : ℕ) = p := by
    exact extend_val_ge d p hn hpn
      (Fin.last k) (Nat.le_refl k)
  rw [hfirst, hlast]

theorem extend_admissible {n k : ℕ}
    (d : SideTuple n k)
    (p : ℕ) (hn : 1 ≤ n) (hpn : n < p)
    (hd : IsAdmissible d) :
    IsAdmissible (extend d p hn hpn) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    by_cases hi : i.val < k
    · rw [extend_val_lt d p hn hpn i hi]
      exact hd.1 ⟨i.val, hi⟩
    · have hge : k ≤ i.val := by omega
      rw [extend_val_ge d p hn hpn i hge]
      exact lt_trans (show 0 < n from hn) hpn
  · intro i j hij
    change i.val ≤ j.val at hij
    change (extend d p hn hpn i).val ≤
      (extend d p hn hpn j).val
    by_cases hj : j.val < k
    · have hi : i.val < k := by omega
      rw [extend_val_lt d p hn hpn i hi,
        extend_val_lt d p hn hpn j hj]
      exact hd.2.1
        (show (⟨i.val, hi⟩ : Fin k) ≤
          ⟨j.val, hj⟩ from hij)
    · have hj' : k ≤ j.val := by omega
      rw [extend_val_ge d p hn hpn j hj']
      by_cases hi : i.val < k
      · rw [extend_val_lt d p hn hpn i hi]
        have h := (d ⟨i.val, hi⟩).isLt
        omega
      · have hi' : k ≤ i.val := by omega
        rw [extend_val_ge d p hn hpn i hi']
  · rw [← edges_volume, edges_extend,
      List.prod_append, edges_volume, hd.2.2]
    simp

theorem extend_injective {n k : ℕ}
    (d e : SideTuple n k)
    (p : ℕ) (hn : 1 ≤ n) (hpn : n < p)
    (h : extend d p hn hpn = extend e p hn hpn) :
    d = e := by
  funext i
  apply Fin.ext
  have hi := congrArg
    (fun f : SideTuple (n * p) (k + 1) =>
      (f i.castSucc).val) h
  change (extend d p hn hpn i.castSucc).val =
    (extend e p hn hpn i.castSucc).val at hi
  rw [extend_val_lt d p hn hpn i.castSucc i.isLt,
    extend_val_lt e p hn hpn i.castSucc i.isLt] at hi
  exact hi

theorem realize_extend
    {n k A : ℕ}
    {d : SideTuple n k}
    (p : ℕ) (hn : 1 ≤ n) (hpn : n < p)
    (hd : Realizes d A) :
    Realizes (extend d p hn hpn) (n + p * A) := by
  refine ⟨extend_admissible d p hn hpn hd.1, ?_⟩
  rw [edges_extend, surface_append_one,
    edges_volume, hd.1.2.2, hd.2]

theorem collision_lift
    {n k p : ℕ}
    (hk : 1 ≤ k)
    (hn : 1 ≤ n)
    (hp : Nat.Prime p)
    (hpn : n < p)
    (hc : Collision n k) :
    Collision (n * p) (k + 1) := by
  obtain ⟨A, hl, d, e, hd, he, hne⟩ := hc
  refine ⟨n + p * A,
    lower_lift
      (k := k) (n := n) (A := A) (p := p)
      hk hn hp hpn hl,
    extend d p hn hpn,
    extend e p hn hpn,
    realize_extend p hn hpn hd,
    realize_extend p hn hpn he, ?_⟩
  intro h
  exact hne (extend_injective d e p hn hpn h)

theorem collision_all_steps (s : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ Collision n (3 + s) := by
  induction s with
  | zero =>
      exact ⟨N, N_pos, base_collision⟩
  | succ s ih =>
      obtain ⟨n, hn, hc⟩ := ih
      obtain ⟨p, hpn, hp⟩ :=
        Nat.exists_infinite_primes (n + 1)
      have hlt : n < p := hpn
      have hk : 1 ≤ 3 + s := by omega
      have hnp : 1 ≤ n * p :=
        Nat.mul_pos hn hp.pos
      have hc' : Collision (n * p) ((3 + s) + 1) :=
        collision_lift
          (n := n) (k := 3 + s) (p := p)
          hk hn hp hlt hc
      refine ⟨n * p, hnp, ?_⟩
      change Collision (n * p) ((3 + s) + 1)
      exact hc'

theorem nonunique_every_dimension_proof
    (k : ℕ) (hk : 3 ≤ k) :
    ∃ n : ℕ, 1 ≤ n ∧
      ¬ (∃! d : SideTuple n k, IsMinimizer d) := by
  obtain ⟨n, hn, hc⟩ := collision_all_steps (k - 3)
  have heq : 3 + (k - 3) = k := by omega
  rw [heq] at hc
  exact ⟨n, hn, collision_not_unique hc⟩


theorem three_dimensional_explicit_counterexample_proof :
    1 ≤ witnessVolume ∧
    ∃ U₀ V₀ : SideTuple witnessVolume 3,
      U₀ ≠ V₀ ∧
      halfSurfaceArea U₀ = witnessMinHalfSurface ∧
      halfSurfaceArea V₀ = witnessMinHalfSurface ∧
      ∀ d : SideTuple witnessVolume 3, IsMinimizer d ↔ d = U₀ ∨ d = V₀ :=
  ⟨N_pos, U, V, U_ne_V, U_halfSurfaceArea, V_halfSurfaceArea, minimizers_exactly_two⟩

end IntegralBoxUniqueness
