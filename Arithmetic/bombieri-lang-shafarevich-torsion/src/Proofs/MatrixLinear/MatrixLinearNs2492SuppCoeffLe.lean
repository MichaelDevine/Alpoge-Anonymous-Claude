module
public import Proofs.WittSubspace.WittSubspaceNs66MvpolyPolyLog

@[expose] public section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs66.MatrixLinearNs2492
open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.V.PolynomialRingsNs106 System

theorem supp_coeff_le_of_mvpoly_poly_lem_50 {ι : Type} (P Q : MvPolynomial ι ℤ) :
    ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  have hP : ∑ a ∈ P.support ∪ Q.support, (P.coeff a).natAbs =
      ∑ a ∈ P.support, (P.coeff a).natAbs :=
    (Finset.sum_subset Finset.subset_union_left fun a _ ha => by
      rw [notMem_support_iff.mp ha, Int.natAbs_zero]).symm
  have hQ : ∑ a ∈ P.support ∪ Q.support, (Q.coeff a).natAbs =
      ∑ a ∈ Q.support, (Q.coeff a).natAbs :=
    (Finset.sum_subset Finset.subset_union_right fun a _ ha => by
      rw [notMem_support_iff.mp ha, Int.natAbs_zero]).symm
  calc ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs
      ≤ ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset support_add
    _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P.coeff a).natAbs + (Q.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)
    _ = _ := by rw [Finset.sum_add_distrib, hP, hQ]

theorem supp_coeff_le_of_mvpoly_poly_lem_32 {ι κ : Type} (s : Finset κ)
    (P : κ → MvPolynomial ι ℤ) :
    ∑ a ∈ (∑ k ∈ s, P k).support, ((∑ k ∈ s, P k).coeff a).natAbs ≤
      ∑ k ∈ s, ∑ a ∈ (P k).support, ((P k).coeff a).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    exact (supp_coeff_le_of_mvpoly_poly_lem_50 _ _).trans (Nat.add_le_add_left ih _)

theorem supp_coeff_sum_mem_lem_12 {ι : Type} (s : ι →₀ ℕ) (c : ℤ) :
    ∑ a ∈ (monomial s c).support, ((monomial s c).coeff a).natAbs = c.natAbs := by
  classical
  rw [support_monomial]
  split_ifs with h <;> simp [h]

theorem polynomial_rings_prop_lem_1102 {ι : Type} {g : ℕ} (s : ι →₀ ℕ) (c : ℤ)
    (hs : (s.sum fun _ e => e) ≤ g) (hc : c.natAbs ≤ 2 ^ g) : Bounded2 g (monomial s c) :=
  ⟨(totalDegree_monomial_le s c).trans hs, by rwa [supp_coeff_sum_mem_lem_12]⟩

theorem matrix_linear_prop_lem_1038 {ι : Type} {g : ℕ} (s t : ι →₀ ℕ) (c d : ℤ)
    (hs : (s.sum fun _ e => e) ≤ g) (ht : (t.sum fun _ e => e) ≤ g)
    (hcd : c.natAbs + d.natAbs ≤ 2 ^ g) : Bounded2 g (monomial s c + monomial t d) := by
  refine ⟨(totalDegree_add _ _).trans (max_le ?_ ?_), ?_⟩
  · exact (totalDegree_monomial_le s c).trans hs
  · exact (totalDegree_monomial_le t d).trans ht
  · refine (supp_coeff_le_of_mvpoly_poly_lem_50 _ _).trans ?_
    rwa [supp_coeff_sum_mem_lem_12, supp_coeff_sum_mem_lem_12]

theorem supp_coeff_mem_of_mvpoly_poly_lem_74 {ι τ : Type} {f : ι → τ} (hf : Function.Injective f)
    (P : MvPolynomial ι ℤ) :
    ∑ b ∈ (rename f P).support, ((rename f P).coeff b).natAbs =
      ∑ b ∈ P.support, (P.coeff b).natAbs := by
  classical
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simp [coeff_rename_mapDomain f hf]

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1020 {ι τ : Type} {g : ℕ} {f : ι → τ} (hf : Function.Injective f)
    {P : MvPolynomial ι ℤ} (hP : Bounded2 g P) : Bounded2 g (rename f P) :=
  ⟨(totalDegree_rename_le _ _).trans hP.1, (supp_coeff_mem_of_mvpoly_poly_lem_74 hf P).le.trans hP.2⟩

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {ι : Type} {g g' : ℕ} {P : MvPolynomial ι ℤ} (hP : Bounded2 g P)
    (hg : g ≤ g') : Bounded2 g' P :=
  ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem matrix_linear_prop_lem_570 {ι : Type} {g : ℕ} (hg : 2 ≤ g) (a b : ι) {c : ℕ}
    (hc : c ≤ 2) : Bounded2 g (X a + C (c : ℤ) * X b) := by
  have h : 2 ^ 2 ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg
  rw [C_mul_X_eq_monomial]
  exact matrix_linear_prop_lem_1038 _ _ _ _ (by simp; omega) (by simp; omega) (by simp; omega)

theorem mvpoly_poly_prop_lem_314 {ι : Type} {g : ℕ} (hg : 1 ≤ g) (a : ι) :
    Bounded2 g (X a - 1 : MvPolynomial ι ℤ) := by
  have h : 2 ^ 1 ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg
  rw [sub_eq_add_neg, ← C_1, ← C_neg, C_apply]
  exact matrix_linear_prop_lem_1038 _ _ _ _ (by simp; omega) (by simp) (by simp; omega)

theorem mvpoly_poly_inj_le_lem_8 {ι : Type} {g : ℕ} (hg : 1 ≤ g) (a : ι) :
    Bounded2 g (X a : MvPolynomial ι ℤ) :=
  polynomial_rings_prop_lem_1102 _ _ (by simp; omega) (by rw [Int.natAbs_one]; exact Nat.one_le_two_pow)

theorem mvpoly_poly_tot_deg_le_lem_60 {ι : Type} {g : ℕ} {c : ℕ} (hc : c ≤ 2 ^ g) :
    Bounded2 g (C (c : ℤ) : MvPolynomial ι ℤ) := by
  rw [C_apply]
  exact polynomial_rings_prop_lem_1102 _ _ (by simp) (by simpa using hc)

theorem mvpoly_poly_deriv_eq_lem_66 {V F : Type} [Fintype V] [Field F]
    (w y : V → F) (a : V) : ∑ l, w l * aeval y (pderiv l (X a : MvPolynomial V ℤ)) = w a := by
  classical
  rw [Finset.sum_eq_single a (fun l _ hl => by rw [pderiv_X_of_ne hl.symm, map_zero, mul_zero])
    fun h => absurd (Finset.mem_univ a) h, pderiv_X_self, map_one, mul_one]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_662 {ι : Type} {φ : MvPolynomial ι ℤ} {D : ℕ}
    (hφ : φ.IsHomogeneous D) (t : ℚ) (z : ι → ℚ) : aeval (t • z) φ = t ^ D * aeval z φ := by
  conv_lhs => rw [φ.as_sum]
  conv_rhs => rw [φ.as_sum]
  simp only [map_sum, aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [hφ.degree_eq_sum_deg_support hα, ← Finset.prod_pow_eq_pow_sum]
  simp only [Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]
  ring

def mvpolyPolySumDef_48 {σ : Type} (s₀ : σ) (p : MvPolynomial σ ℤ) :
    MvPolynomial σ ℤ :=
  ∑ α ∈ p.support, monomial (α + Finsupp.single s₀ (p.totalDegree - Finsupp.degree α)) (p.coeff α)

theorem matrix_linear_prop_of_mvpoly_poly_lem_218 {σ : Type} (s₀ : σ)
    (p : MvPolynomial σ ℤ) : (mvpolyPolySumDef_48 s₀ p).IsHomogeneous p.totalDegree := by
  refine IsHomogeneous.sum _ _ _ fun α hα => isHomogeneous_monomial _ ?_
  have h : Finsupp.degree α ≤ p.totalDegree := le_totalDegree hα
  rw [map_add, Finsupp.degree_single]
  omega

theorem artin_galois_eq_of_mvpoly_poly_lem_86 {σ A : Type} [CommRing A] (s₀ : σ)
    (p : MvPolynomial σ ℤ) (f : σ → A) (hf : f s₀ = 1) :
    aeval f (mvpolyPolySumDef_48 s₀ p) = aeval f p := by
  conv_rhs => rw [p.as_sum]
  simp only [mvpolyPolySumDef_48, map_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (by simp), hf, one_pow, mul_one]

theorem supp_coeff_le_of_mvpoly_poly_lem_34 {σ : Type} (s₀ : σ)
    (p : MvPolynomial σ ℤ) :
    ∑ a ∈ (mvpolyPolySumDef_48 s₀ p).support, ((mvpolyPolySumDef_48 s₀ p).coeff a).natAbs ≤
      ∑ a ∈ p.support, (p.coeff a).natAbs :=
  (supp_coeff_le_of_mvpoly_poly_lem_32 _ _).trans
    (Finset.sum_le_sum fun _ _ => (supp_coeff_sum_mem_lem_12 _ _).le)

theorem matrix_linear_ne_zero_of_mvpoly_poly_lem_10 {σ : Type} (s₀ : σ) {P : σ → Prop}
    (hP : ∀ s, P s → s ≠ s₀) {H : MvPolynomial (Subtype P) ℤ} (hH : H ≠ 0) :
    mvpolyPolySumDef_48 s₀ (rename Subtype.val H) ≠ 0 := by
  classical
  intro h0
  have key := artin_galois_eq_of_mvpoly_poly_lem_86 s₀ (rename Subtype.val H)
    (fun s => if s = s₀ then (1 : MvPolynomial σ ℤ) else X s) (by simp)
  have zmodDef_48 : ((fun s => if s = s₀ then (1 : MvPolynomial σ ℤ) else X s) ∘ Subtype.val :
      Subtype P → _) = X ∘ Subtype.val := funext fun t => by simp [hP t.1 t.2]
  rw [h0, map_zero, aeval_rename, zmodDef_48] at key
  refine hH (rename_injective _ Subtype.val_injective ?_)
  rw [map_zero, rename_eq_aeval]
  exact key.symm

abbrev MatrixLinearStruct296 (S : System) (lead : S.B → S.σ) : Type :=
  {s : S.σ // ¬lead (S.β (.inl s)) ≠ s}

def matrixLinearDef_892 (S : System) (lead : S.B → S.σ) :
    S.σ ⊕ S.ν ≃ S.WittSubspaceNs64 lead ⊕ (MatrixLinearStruct296 S lead ⊕ S.ν) :=
  (Equiv.sumCongr (Equiv.sumCompl fun s => lead (S.β (.inl s)) ≠ s).symm (Equiv.refl S.ν)).trans
    (Equiv.sumAssoc _ _ _)

theorem matrix_linear_eq_lem_8582 (S : System) (lead : S.B → S.σ) (t : S.WittSubspaceNs64 lead) :
    (matrixLinearDef_892 S lead).symm (.inl t) = .inl t.1 := by
  simp [matrixLinearDef_892]

theorem matrix_linear_eq_lem_8326 (S : System) (lead : S.B → S.σ) (s : MatrixLinearStruct296 S lead) :
    (matrixLinearDef_892 S lead).symm (.inr (.inl s)) = .inl s.1 := by
  simp [matrixLinearDef_892]

theorem matrix_linear_eq_lem_7730 (S : System) (lead : S.B → S.σ) (j : S.ν) :
    matrixLinearDef_892 S lead (.inr j) = .inr (.inr j) := by
  simp [matrixLinearDef_892]

def mvpolyPolyDef_468 (S : System) (lead : S.B → S.σ) :
    MatrixLinearStruct296 S lead ⊕ S.ν → MvPolynomial (S.WittSubspaceNs64 lead ⊕ (MatrixLinearStruct296 S lead ⊕ S.ν)) ℤ :=
  Sum.elim (fun s => X (.inr (.inl s)) - 1) fun i => rename (matrixLinearDef_892 S lead) (S.ρ i)

theorem abelian_heights_eq_lem_1610 (S : System) (lead : S.B → S.σ) {F : Type} [Field F]
    (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) (h : S.MatrixLinearNs104 x v) (hN : S.IsWittSubspaceNeZeroPred14 lead x) :
    Tangent2 (mvpolyPolyDef_468 S lead) (x ∘ (matrixLinearDef_892 S lead).symm)
      fun s => v s.1 ∘ (matrixLinearDef_892 S lead).symm := by
  classical
  obtain ⟨h0, diff_det_eq_of_matrix_lem_6, core_arithmetic_eq_lem_15176, hsum⟩ := h
  set e := matrixLinearDef_892 S lead with he
  have heval : ∀ P : MvPolynomial (S.σ ⊕ S.ν) ℤ, aeval (x ∘ e.symm) (rename e P) = aeval x P :=
    fun P => by rw [aeval_rename]; simp [Function.comp_def]
  have h_step_hyp_22220 : ∀ (l : S.σ ⊕ S.ν) (P : MvPolynomial (S.σ ⊕ S.ν) ℤ),
      aeval (x ∘ e.symm) (pderiv (e l) (rename e P)) = aeval x (pderiv l P) :=
    fun l P => by rw [pderiv_rename e.injective, heval]
  have hlead : ∀ s : MatrixLinearStruct296 S lead, x (.inl s.1) = 1 := fun s => by
    have h1 := hN.2 s.1
    rwa [not_not.mp s.2] at h1
  refine ⟨?_, ?_, fun s t => ?_, ?_⟩
  · rintro (s | i)
    · simp [mvpolyPolyDef_468, he, matrix_linear_eq_lem_8326, hlead]
    · simp only [mvpolyPolyDef_468, Sum.elim_inr, ← he, heval, h0]
  · set M := Matrix.of fun i j : MatrixLinearStruct296 S lead ⊕ S.ν =>
      aeval (x ∘ e.symm) (pderiv (.inr j) (mvpolyPolyDef_468 S lead i))
    have h12 : M.toBlocks₁₂ = 0 := by
      ext s j
      simp [M, Matrix.toBlocks₁₂, mvpolyPolyDef_468, pderiv_X]
    have h_step_hyp_13094 : M.toBlocks₁₁ = 1 := by
      ext s s'
      by_cases hs : s = s'
      · subst hs
        simp [M, Matrix.toBlocks₁₁, mvpolyPolyDef_468]
      · simp [M, Matrix.toBlocks₁₁, mvpolyPolyDef_468, hs]
    have h_step_hyp_13280 : M.toBlocks₂₂ = Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i)) := by
      ext i j
      simp only [M, Matrix.toBlocks₂₂, Matrix.of_apply, mvpolyPolyDef_468, Sum.elim_inr]
      rw [← matrix_linear_eq_lem_7730 S lead j, h_step_hyp_22220]
    change M.det ≠ 0
    rw [← Matrix.fromBlocks_toBlocks M, h12, h_step_hyp_13094, h_step_hyp_13280, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_one, one_mul]
    exact diff_det_eq_of_matrix_lem_6
  · change v s.1 (e.symm (.inl t)) = _
    rw [he, matrix_linear_eq_lem_8582, core_arithmetic_eq_lem_15176]
    by_cases hst : s = t
    · simp [hst]
    · have hst' : s.1 ≠ t.1 := fun h => hst (Subtype.ext h)
      simp [hst, hst']
  · rintro s (s' | i)
    · simp only [mvpolyPolyDef_468, Sum.elim_inl, map_sub, pderiv_one, sub_zero, Function.comp_apply]
      rw [mvpoly_poly_deriv_eq_lem_66 (fun l => v s.1 (e.symm l)), he, matrix_linear_eq_lem_8326, core_arithmetic_eq_lem_15176]
      simp only [ite_eq_right_iff, one_ne_zero, imp_false]
      intro hss
      have h2 := s.2
      rw [hss] at h2
      exact h2 (not_not.mp s'.2)
    · simp only [mvpolyPolyDef_468, Sum.elim_inr]
      rw [← e.sum_comp]
      simp only [Function.comp_apply, Equiv.symm_apply_apply, ← he, h_step_hyp_22220]
      exact hsum s.1 i

open Classical in
def mvpolyPolyDef_1326 {ι V F : Type} [Field F] (e : ι ≃ V) (x : ι → F) (m : ι × ι × Fin 3) :
    MvPolynomial V ℤ :=
  if x m.2.1 = 0 then 1 else X (e m.2.1)

open Classical in
def mvpolyPolyDef_1336 {ι V F : Type} [Field F] (e : ι ≃ V) (x : ι → F) (m : ι × ι × Fin 3) :
    MvPolynomial V ℤ :=
  if x m.2.1 = 0 then C ((m.2.2 : ℕ) : ℤ) else X (e m.1) + C ((m.2.2 : ℕ) : ℤ) * X (e m.2.1)

def matrixLinearDef_1616 {ι F : Type} [Field F] (x : ι → F) (m : ι × ι × Fin 3) : F :=
  x m.1 / x m.2.1 + ((m.2.2 : ℕ) : F)

def matrixLinearDef_88 {σ ι F : Type} [Field F] (x : ι → F) (v : σ → ι → F) (s : σ)
    (m : ι × ι × Fin 3) : F :=
  (v s m.1 * x m.2.1 - x m.1 * v s m.2.1) / x m.2.1 ^ 2

theorem polynomial_rings_prop_lem_190 {ι V F : Type} [Field F] {g : ℕ} (hg : 2 ≤ g) (e : ι ≃ V)
    (x : ι → F) (m : ι × ι × Fin 3) : Bounded2 g (mvpolyPolyDef_1336 e x m) ∧ Bounded2 g (mvpolyPolyDef_1326 e x m) := by
  have hc : (m.2.2 : ℕ) ≤ 2 := Nat.le_of_lt_succ m.2.2.isLt
  have h2 : 2 ≤ 2 ^ g := hg.trans Nat.lt_two_pow_self.le
  unfold mvpolyPolyDef_1336 mvpolyPolyDef_1326
  split_ifs
  · refine ⟨mvpoly_poly_tot_deg_le_lem_60 (hc.trans h2), ?_⟩
    simpa using mvpoly_poly_tot_deg_le_lem_60 (ι := V) (c := 1) (h2.trans' (by norm_num))
  · exact ⟨matrix_linear_prop_lem_570 hg _ _ hc, mvpoly_poly_inj_le_lem_8 (by omega) _⟩

theorem matrix_linear_ne_zero_lem_314 {ι V F : Type} [Field F] (e : ι ≃ V) (x : ι → F)
    (m : ι × ι × Fin 3) : aeval (x ∘ e.symm) (mvpolyPolyDef_1326 e x m) ≠ 0 ∧
      aeval (x ∘ e.symm) (mvpolyPolyDef_1326 e x m) * matrixLinearDef_1616 x m =
        aeval (x ∘ e.symm) (mvpolyPolyDef_1336 e x m) := by
  unfold mvpolyPolyDef_1326 mvpolyPolyDef_1336 matrixLinearDef_1616
  split_ifs with h
  · simp [h]
  · refine ⟨by simpa using h, ?_⟩
    simp
    field_simp

theorem deriv_sum_eq_lem_28 {σ ι V F : Type} [Fintype V] [Field F] (e : ι ≃ V) (x : ι → F)
    (v : σ → ι → F) (s : σ) (m : ι × ι × Fin 3) :
    aeval (x ∘ e.symm) (mvpolyPolyDef_1326 e x m) * matrixLinearDef_88 x v s m =
      ∑ l, (v s ∘ e.symm) l * (aeval (x ∘ e.symm) (pderiv l (mvpolyPolyDef_1336 e x m)) -
        aeval (x ∘ e.symm) (pderiv l (mvpolyPolyDef_1326 e x m)) * matrixLinearDef_1616 x m) := by
  unfold mvpolyPolyDef_1326 mvpolyPolyDef_1336 matrixLinearDef_1616 matrixLinearDef_88
  split_ifs with h
  · simp [h]
  · have key : ∀ l, (v s ∘ e.symm) l * (aeval (x ∘ e.symm)
          (pderiv l (X (e m.1) + C ((m.2.2 : ℕ) : ℤ) * X (e m.2.1))) -
          aeval (x ∘ e.symm) (pderiv l (X (e m.2.1))) * (x m.1 / x m.2.1 + ((m.2.2 : ℕ) : F))) =
        (v s ∘ e.symm) l * aeval (x ∘ e.symm) (pderiv l (X (e m.1))) +
          (((m.2.2 : ℕ) : F) - (x m.1 / x m.2.1 + ((m.2.2 : ℕ) : F))) *
            ((v s ∘ e.symm) l * aeval (x ∘ e.symm) (pderiv l (X (e m.2.1)))) := fun l => by
      rw [map_add, pderiv_C_mul, map_add, map_mul, aeval_C]
      simp only [algebraMap_int_eq, Int.coe_castRingHom, Int.cast_natCast]
      ring
    rw [Finset.sum_congr rfl fun l _ => key l, Finset.sum_add_distrib, ← Finset.mul_sum,
      mvpoly_poly_deriv_eq_lem_66, mvpoly_poly_deriv_eq_lem_66]
    simp only [Function.comp_apply, Equiv.symm_apply_apply, aeval_X]
    field_simp
    ring

end Arithmetic2.V.WittSubspaceNs66.MatrixLinearNs2492
