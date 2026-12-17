module
public import Proofs.General.AuxDefs20
public import Proofs.IntermediateField.IntermediateFieldValuationPolyDefs2
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4104
open Dual Polynomial IntermediateField
open scoped NNReal

namespace AuxNs354

theorem aux_sym_10893 (s : aux_sym_3292) (N : ℕ) : s.v N ≤ 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    push_cast
    exact (s.v.map_add _ _).trans (max_le ih (by simp))

theorem aux_eq_lem_15301 (s : aux_sym_3292) {n : ℕ} (hn : 0 < n) : s.v ((s.p ^ n - 1 : ℕ) : aux_sym_7787) = 1 := by
  refine le_antisymm (aux_sym_10893 s _) (not_lt.1 fun hlt => ?_)
  have hp1 : 1 ≤ s.p ^ n := Nat.one_le_pow _ _ s.prime.pos
  have hpn : s.v ((s.p ^ n : ℕ) : aux_sym_7787) < 1 := by
    push_cast
    rw [map_pow]
    exact pow_lt_one₀ zero_le s.lt hn.ne'
  have h1 : (1 : aux_sym_7787) = ((s.p ^ n : ℕ) : aux_sym_7787) - ((s.p ^ n - 1 : ℕ) : aux_sym_7787) := by
    rw [Nat.cast_sub hp1]
    ring
  have h2 := s.v.map_sub ((s.p ^ n : ℕ) : aux_sym_7787) ((s.p ^ n - 1 : ℕ) : aux_sym_7787)
  rw [← h1, map_one] at h2
  exact lt_irrefl _ (h2.trans_lt (max_lt hpn hlt))

def auxDef_12236 (s : aux_sym_3292) : Set aux_sym_7787 := {d | ∃ n : ℕ, 0 < n ∧ d ^ s.p ^ n = d}

theorem subfield_lem (hF : AuxStruct299) (s : aux_sym_3292) : auxDef_3499 s (Subfield.closure (auxDef_12236 s)) := by
  intro c hc
  obtain ⟨n, hn, hlt⟩ := (hF.aux_sym_2341 s).2.1 c hc
  have hq : 1 < s.p ^ n := Nat.one_lt_pow hn.ne' s.prime.one_lt
  set P : aux_sym_7787[X] := X ^ s.p ^ n - X with hP
  have h_step_1237 : P.Monic := by
    apply Polynomial.monic_X_pow_sub
    rw [degree_X]
    exact_mod_cast hq
  have heval : c ^ s.p ^ n - c = (P.roots.map fun d => c - d).prod := by
    have h := (IsAlgClosed.splits P).eval_eq_prod_roots c
    rw [h_step_1237.leadingCoeff, one_mul] at h
    simpa [hP] using h
  by_contra aux_sym_3246
  push_neg at aux_sym_3246
  have aux_sym_1561 : ∀ d ∈ P.roots, 1 ≤ s.v (c - d) := fun d hd => aux_sym_3246 d (Subfield.subset_closure ⟨n, hn, by
      have h := (mem_roots h_step_1237.ne_zero).1 hd
      simpa [hP, sub_eq_zero] using h⟩)
  have h1 : 1 ≤ s.v (c ^ s.p ^ n - c) := by
    rw [heval, map_multiset_prod, Multiset.map_map]
    refine Multiset.one_le_prod_of_one_le fun x hx => ?_
    obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.1 hx
    exact aux_sym_1561 d hd
  exact absurd hlt (not_lt.2 h1)

theorem ne_zero_of_valuation_alg_hom_lem_2 {F : Type} [Field F] [Algebra aux_sym_7787 F] {s : aux_sym_3292} {v : Valuation F ℝ≥0} {K : Subfield F}
    {π : aux_sym_7787} (aux_sym_6589 : ∀ c, v (algebraMap aux_sym_7787 F c) = s.v c) (hK : AuxNs2493 s v K π) {N : ℕ} (hN : 0 < N)
    (hN1 : s.v (N : aux_sym_7787) = 1) {y : F} (hy : y ^ N = 1) :
    ∀ x ∈ (adjoin K {y}).toSubfield, x ≠ 0 → ∃ n : ℤ, v x = s.v π ^ n := by
  obtain ⟨h_step_27302, aux_sym_5293, h_step_13317, hdisc⟩ := hK
  have hvy : v y = 1 := by
    have h : v y ^ N = 1 := by rw [← map_pow, hy, map_one]
    exact (pow_eq_one_iff_of_nonneg zero_le hN.ne').1 h
  have hr0 : 0 < s.v π := (Valuation.pos_iff _).2 aux_sym_5293
  have key : ∀ r : K[X], aeval y r ≠ 0 → ∃ n : ℤ, v (aeval y r) = s.v π ^ n := by
    intro r hr
    have hf : aeval y (X ^ N - 1 : F[X]) = 0 := by simp [hy]
    have hf' : v (aeval y (derivative (X ^ N - 1 : F[X]))) = 1 := by
      rw [derivative_sub, derivative_X_pow, derivative_one, sub_zero, map_mul, aeval_C, map_pow, aeval_X,
        map_mul, map_pow, hvy, one_pow, mul_one]
      rw [show algebraMap F F (N : F) = algebraMap aux_sym_7787 F (N : aux_sym_7787) by simp, aux_sym_6589, hN1]
    have hfc : ∀ i, v (algebraMap F F ((X ^ N - 1 : F[X]).coeff i)) ≤ 1 := by
      intro i
      rw [coeff_sub, coeff_X_pow, coeff_one]
      split_ifs <;> simp
    have hfK : ∀ i, (X ^ N - 1 : F[X]).coeff i ∈ K := by
      intro i
      rw [coeff_sub, coeff_X_pow, coeff_one]
      exact sub_mem (by split_ifs <;> simp) (by split_ifs <;> simp)
    have h_step_55273 : ∀ i, (r.map (algebraMap K F)).coeff i ∈ K := fun i => by
      rw [coeff_map]
      exact (r.coeff i).2
    have hc : aeval y (r.map (algebraMap K F)) ≠ 0 := by
      rwa [aeval_map_algebraMap]
    obtain ⟨m, n, α, β, -, hα, hβ, e⟩ := poly_alg_hom_le_of_subfield_lem v y (E := F) hf hf' hfc hvy.le
      (K₀ := K) hfK (ϖ := algebraMap aux_sym_7787 F π) h_step_27302 (by simpa [aux_sym_6589] using hr0) (by simpa [aux_sym_6589] using h_step_13317)
      (fun x hx hx0 => by
        obtain ⟨k, hk⟩ := hdisc x hx hx0
        exact ⟨k, by simpa [aux_sym_6589] using hk⟩) h_step_55273 hc
    rw [aeval_map_algebraMap] at e
    have h := congrArg v e
    simp only [map_mul, map_pow, hα, hβ, mul_one, Algebra.algebraMap_self, RingHom.id_apply, aux_sym_6589] at h
    refine ⟨(n : ℤ) - m, ?_⟩
    rw [zpow_sub₀ hr0.ne', zpow_natCast, zpow_natCast, ← h, mul_div_cancel_left₀ _ (pow_ne_zero _ hr0.ne')]
  intro x hx hx0
  rw [IntermediateField.mem_toSubfield, mem_adjoin_simple_iff] at hx
  obtain ⟨a, b, rfl⟩ := hx
  have ha : aeval y a ≠ 0 := fun h => hx0 (by rw [h, zero_div])
  have hb : aeval y b ≠ 0 := fun h => hx0 (by rw [h, div_zero])
  obtain ⟨i, hi⟩ := key a ha
  obtain ⟨j, hj⟩ := key b hb
  exact ⟨i - j, by rw [map_div₀, hi, hj, zpow_sub₀ hr0.ne']⟩

def auxDef_2189 (s : aux_sym_3292) (n : ℕ) : ℕ := s.p ^ (n + 1).factorial - 1

theorem aux_lt_lem_217 (s : aux_sym_3292) (n : ℕ) : 0 < auxDef_2189 s n :=
  Nat.sub_pos_of_lt (Nat.one_lt_pow (Nat.factorial_pos _).ne' s.prime.one_lt)

theorem aux_lem_14259 (p k m : ℕ) : p ^ k - 1 ∣ p ^ (k * m) - 1 := by
  simpa only [one_pow, pow_mul] using Nat.sub_dvd_pow_sub_pow (p ^ k) 1 m

end AuxNs354

open AuxNs354 in
public theorem aux_lem_24260 : AuxNs6271 := by
  intro hF s
  refine ⟨Subfield.closure (auxDef_12236 s), subfield_lem hF s, fun F _ _ v K π aux_sym_6589 hK => ?_⟩
  classical
  have hprim : ∀ n : ℕ, ∃ ξ : aux_sym_7787, IsPrimitiveRoot ξ (auxDef_2189 s n) := fun n => by
    haveI : NeZero ((auxDef_2189 s n : ℕ) : aux_sym_7787) := ⟨Nat.cast_ne_zero.2 (aux_lt_lem_217 s n).ne'⟩
    exact HasEnoughRootsOfUnity.exists_primitiveRoot aux_sym_7787 (auxDef_2189 s n)
  choose ξ hξ using hprim
  have aux_sym_5406 : ∀ n (d : aux_sym_7787), d ^ auxDef_2189 s n = 1 → ∃ i, ξ n ^ i = d := fun n d hd => by
    haveI : NeZero (auxDef_2189 s n) := ⟨(aux_lt_lem_217 s n).ne'⟩
    obtain ⟨i, -, hi⟩ := (hξ n).eq_pow_of_pow_eq_one hd
    exact ⟨i, hi⟩
  let T : ℕ → Subfield F := fun n => (adjoin K {algebraMap aux_sym_7787 F (ξ n)}).toSubfield
  have hT : ∀ n (d : aux_sym_7787), d ^ auxDef_2189 s n = 1 → algebraMap aux_sym_7787 F d ∈ T n := fun n d hd => by
    obtain ⟨i, rfl⟩ := aux_sym_5406 n d hd
    rw [map_pow]
    exact pow_mem (subset_adjoin K _ (Set.mem_singleton _)) i
  have hmono : Monotone T := by
    refine monotone_nat_of_le_succ fun n => ?_
    have hdvd : auxDef_2189 s n ∣ auxDef_2189 s (n + 1) := by
      have h := aux_lem_14259 s.p (n + 1).factorial (n + 2)
      rwa [mul_comm, ← Nat.factorial_succ] at h
    have hmem : algebraMap aux_sym_7787 F (ξ n) ∈ adjoin K {algebraMap aux_sym_7787 F (ξ (n + 1))} := by
      obtain ⟨k, hk⟩ := hdvd
      exact hT (n + 1) (ξ n) (by rw [hk, pow_mul, (hξ n).pow_eq_one, one_pow])
    intro x hx
    exact adjoin_simple_le_iff.2 hmem hx
  have hdir : Directed (· ≤ ·) T := hmono.directed_le
  have hK0 : ∀ x ∈ K, x ∈ T 0 := fun x hx => by
    change x ∈ adjoin K _
    exact IntermediateField.algebraMap_mem _ (⟨x, hx⟩ : K)
  have hroots : Subfield.closure (auxDef_12236 s) ≤ (⨆ n, T n).comap (algebraMap aux_sym_7787 F) := by
    rw [Subfield.closure_le]
    rintro d ⟨k, hk, hd⟩
    change algebraMap aux_sym_7787 F d ∈ ⨆ n, T n
    rw [Subfield.mem_iSup_of_directed hdir]
    by_cases aux_sym_6653 : d = 0
    · exact ⟨0, by rw [aux_sym_6653, map_zero]; exact zero_mem _⟩
    refine ⟨k - 1, hT (k - 1) d ?_⟩
    have aux_sym_6640 : k - 1 + 1 = k := Nat.sub_add_cancel hk
    have hdvd : s.p ^ k - 1 ∣ auxDef_2189 s (k - 1) := by
      obtain ⟨m, hm⟩ := Nat.dvd_factorial hk le_rfl
      unfold auxDef_2189
      rw [aux_sym_6640, hm]
      exact aux_lem_14259 s.p k m
    have aux_sym_3753 : d ^ (s.p ^ k - 1) = 1 := by
      have hp1 : 1 ≤ s.p ^ k := Nat.one_le_pow _ _ s.prime.pos
      have h : d * d ^ (s.p ^ k - 1) = d * 1 := by
        rw [mul_one, ← pow_succ', Nat.sub_add_cancel hp1, hd]
      exact mul_left_cancel₀ aux_sym_6653 h
    obtain ⟨m, hm⟩ := hdvd
    rw [hm, pow_mul, aux_sym_3753, one_pow]
  have aux_sym_446 : Subfield.closure ((K : Set F) ∪ algebraMap aux_sym_7787 F '' Subfield.closure (auxDef_12236 s)) ≤
      ⨆ n, T n := by
    rw [Subfield.closure_le]
    rintro x (hx | ⟨d, hd, rfl⟩)
    · exact (le_iSup T 0) (hK0 x hx)
    · exact hroots hd
  refine ⟨Subfield.subset_closure (Or.inl hK.1), hK.2.1, hK.2.2.1, fun x hx hx0 => ?_⟩
  obtain ⟨n, hn⟩ := (Subfield.mem_iSup_of_directed hdir).1 (aux_sym_446 hx)
  exact ne_zero_of_valuation_alg_hom_lem_2 aux_sym_6589 hK (aux_lt_lem_217 s n) (aux_eq_lem_15301 s (Nat.factorial_pos _))
    (by rw [← map_pow, (hξ n).pow_eq_one, map_one]) x hn hx0

end aux_sym_5167.aux_sym_6953.AuxNs4104
