module
public import Proofs.NumberField.NumberFieldPlaceMvpoly12

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs391.MvpolyMatrixNs42
open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs417 System

theorem coeff_sum_le_of_mvpoly_lem_11 {ι : Type} (P Q : MvPolynomial ι ℤ) :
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

theorem coeff_sum_le_of_mvpoly_lem_5 {ι κ : Type} (s : Finset κ)
    (P : κ → MvPolynomial ι ℤ) :
    ∑ a ∈ (∑ k ∈ s, P k).support, ((∑ k ∈ s, P k).coeff a).natAbs ≤
      ∑ k ∈ s, ∑ a ∈ (P k).support, ((P k).coeff a).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    exact (coeff_sum_le_of_mvpoly_lem_11 _ _).trans (Nat.add_le_add_left ih _)

theorem coeff_sum_eq_lem_8 {ι : Type} (s : ι →₀ ℕ) (c : ℤ) :
    ∑ a ∈ (monomial s c).support, ((monomial s c).coeff a).natAbs = c.natAbs := by
  classical
  rw [support_monomial]
  split_ifs with h <;> simp [h]

theorem aux_lem_17869 {ι : Type} {g : ℕ} (s : ι →₀ ℕ) (c : ℤ)
    (hs : (s.sum fun _ e => e) ≤ g) (hc : c.natAbs ≤ 2 ^ g) : aux_sym_388 g (monomial s c) :=
  ⟨(totalDegree_monomial_le s c).trans hs, by rwa [coeff_sum_eq_lem_8]⟩

theorem of_sum_lem_25 {ι : Type} {g : ℕ} (s t : ι →₀ ℕ) (c d : ℤ)
    (hs : (s.sum fun _ e => e) ≤ g) (ht : (t.sum fun _ e => e) ≤ g)
    (hcd : c.natAbs + d.natAbs ≤ 2 ^ g) : aux_sym_388 g (monomial s c + monomial t d) := by
  refine ⟨(totalDegree_add _ _).trans (max_le ?_ ?_), ?_⟩
  · exact (totalDegree_monomial_le s c).trans hs
  · exact (totalDegree_monomial_le t d).trans ht
  · refine (coeff_sum_le_of_mvpoly_lem_11 _ _).trans ?_
    rwa [coeff_sum_eq_lem_8, coeff_sum_eq_lem_8]

theorem coeff_sum_mem_of_mvpoly_lem_8 {ι τ : Type} {f : ι → τ} (hf : Function.Injective f)
    (P : MvPolynomial ι ℤ) :
    ∑ b ∈ (rename f P).support, ((rename f P).coeff b).natAbs =
      ∑ b ∈ P.support, (P.coeff b).natAbs := by
  classical
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simp [coeff_rename_mapDomain f hf]

theorem aux_sym_10023 {ι τ : Type} {g : ℕ} {f : ι → τ} (hf : Function.Injective f)
    {P : MvPolynomial ι ℤ} (hP : aux_sym_388 g P) : aux_sym_388 g (rename f P) :=
  ⟨(totalDegree_rename_le _ _).trans hP.1, (coeff_sum_mem_of_mvpoly_lem_8 hf P).le.trans hP.2⟩

theorem aux_sym_6714 {ι : Type} {g g' : ℕ} {P : MvPolynomial ι ℤ} (hP : aux_sym_388 g P)
    (hg : g ≤ g') : aux_sym_388 g' P :=
  ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem aux_lem_8100 {ι : Type} {g : ℕ} (hg : 2 ≤ g) (a b : ι) {c : ℕ}
    (hc : c ≤ 2) : aux_sym_388 g (X a + C (c : ℤ) * X b) := by
  have h : 2 ^ 2 ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg
  rw [C_mul_X_eq_monomial]
  exact of_sum_lem_25 _ _ _ _ (by simp; omega) (by simp; omega) (by simp; omega)

theorem mvpoly_lem_255 {ι : Type} {g : ℕ} (hg : 1 ≤ g) (a : ι) :
    aux_sym_388 g (X a - 1 : MvPolynomial ι ℤ) := by
  have h : 2 ^ 1 ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg
  rw [sub_eq_add_neg, ← C_1, ← C_neg, C_apply]
  exact of_sum_lem_25 _ _ _ _ (by simp; omega) (by simp) (by simp; omega)

theorem mvpoly_lem_226 {ι : Type} {g : ℕ} (hg : 1 ≤ g) (a : ι) :
    aux_sym_388 g (X a : MvPolynomial ι ℤ) :=
  aux_lem_17869 _ _ (by simp; omega) (by rw [Int.natAbs_one]; exact Nat.one_le_two_pow)

theorem mvpoly_lem_66 {ι : Type} {g : ℕ} {c : ℕ} (hc : c ≤ 2 ^ g) :
    aux_sym_388 g (C (c : ℤ) : MvPolynomial ι ℤ) := by
  rw [C_apply]
  exact aux_lem_17869 _ _ (by simp) (by simpa using hc)

theorem mvpoly_aeval_eq_lem_32 {V F : Type} [Fintype V] [Field F]
    (w y : V → F) (a : V) : ∑ l, w l * aeval y (pderiv l (X a : MvPolynomial V ℤ)) = w a := by
  classical
  rw [Finset.sum_eq_single a (fun l _ hl => by rw [pderiv_X_of_ne hl.symm, map_zero, mul_zero])
    fun h => absurd (Finset.mem_univ a) h, pderiv_X_self, map_one, mul_one]

theorem aeval_eq_of_mvpoly_lem_114 {ι : Type} {φ : MvPolynomial ι ℤ} {D : ℕ}
    (hφ : φ.IsHomogeneous D) (t : ℚ) (z : ι → ℚ) : aeval (t • z) φ = t ^ D * aeval z φ := by
  conv_lhs => rw [φ.as_sum]
  conv_rhs => rw [φ.as_sum]
  simp only [map_sum, aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [hφ.degree_eq_sum_deg_support hα, ← Finset.prod_pow_eq_pow_sum]
  simp only [Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]
  ring

def mvpolySumDef_27 {σ : Type} (s₀ : σ) (p : MvPolynomial σ ℤ) :
    MvPolynomial σ ℤ :=
  ∑ α ∈ p.support, monomial (α + Finsupp.single s₀ (p.totalDegree - Finsupp.degree α)) (p.coeff α)

theorem of_mvpoly_lem_171 {σ : Type} (s₀ : σ)
    (p : MvPolynomial σ ℤ) : (mvpolySumDef_27 s₀ p).IsHomogeneous p.totalDegree := by
  refine IsHomogeneous.sum _ _ _ fun α hα => isHomogeneous_monomial _ ?_
  have h : Finsupp.degree α ≤ p.totalDegree := le_totalDegree hα
  rw [map_add, Finsupp.degree_single]
  omega

theorem aeval_eq_of_mvpoly_lem_54 {σ A : Type} [CommRing A] (s₀ : σ)
    (p : MvPolynomial σ ℤ) (f : σ → A) (hf : f s₀ = 1) :
    aeval f (mvpolySumDef_27 s₀ p) = aeval f p := by
  conv_rhs => rw [p.as_sum]
  simp only [mvpolySumDef_27, map_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (by simp), hf, one_pow, mul_one]

theorem coeff_sum_le_of_mvpoly_lem_6 {σ : Type} (s₀ : σ)
    (p : MvPolynomial σ ℤ) :
    ∑ a ∈ (mvpolySumDef_27 s₀ p).support, ((mvpolySumDef_27 s₀ p).coeff a).natAbs ≤
      ∑ a ∈ p.support, (p.coeff a).natAbs :=
  (coeff_sum_le_of_mvpoly_lem_5 _ _).trans
    (Finset.sum_le_sum fun _ _ => (coeff_sum_eq_lem_8 _ _).le)

theorem ne_zero_of_mvpoly_lem_17 {σ : Type} (s₀ : σ) {P : σ → Prop}
    (hP : ∀ s, P s → s ≠ s₀) {H : MvPolynomial (Subtype P) ℤ} (hH : H ≠ 0) :
    mvpolySumDef_27 s₀ (rename Subtype.val H) ≠ 0 := by
  classical
  intro h0
  have key := aeval_eq_of_mvpoly_lem_54 s₀ (rename Subtype.val H)
    (fun s => if s = s₀ then (1 : MvPolynomial σ ℤ) else X s) (by simp)
  have aux_sym_1515 : ((fun s => if s = s₀ then (1 : MvPolynomial σ ℤ) else X s) ∘ Subtype.val :
      Subtype P → _) = X ∘ Subtype.val := funext fun t => by simp [hP t.1 t.2]
  rw [h0, map_zero, aeval_rename, aux_sym_1515] at key
  refine hH (rename_injective _ Subtype.val_injective ?_)
  rw [map_zero, rename_eq_aeval]
  exact key.symm

abbrev aux_sym_8496 (S : System) (lead : S.B → S.σ) : Type :=
  {s : S.σ // ¬lead (S.β (.inl s)) ≠ s}

def auxDef_8010 (S : System) (lead : S.B → S.σ) :
    S.σ ⊕ S.ν ≃ S.aux_sym_311 lead ⊕ (aux_sym_8496 S lead ⊕ S.ν) :=
  (Equiv.sumCongr (Equiv.sumCompl fun s => lead (S.β (.inl s)) ≠ s).symm (Equiv.refl S.ν)).trans
    (Equiv.sumAssoc _ _ _)

theorem aux_eq_lem_10089 (S : System) (lead : S.B → S.σ) (t : S.aux_sym_311 lead) :
    (auxDef_8010 S lead).symm (.inl t) = .inl t.1 := by
  simp [auxDef_8010]

theorem aux_eq_lem_9795 (S : System) (lead : S.B → S.σ) (s : aux_sym_8496 S lead) :
    (auxDef_8010 S lead).symm (.inr (.inl s)) = .inl s.1 := by
  simp [auxDef_8010]

theorem aux_eq_lem_9049 (S : System) (lead : S.B → S.σ) (j : S.ν) :
    auxDef_8010 S lead (.inr j) = .inr (.inr j) := by
  simp [auxDef_8010]

def aux_sym_3602 (S : System) (lead : S.B → S.σ) :
    aux_sym_8496 S lead ⊕ S.ν → MvPolynomial (S.aux_sym_311 lead ⊕ (aux_sym_8496 S lead ⊕ S.ν)) ℤ :=
  Sum.elim (fun s => X (.inr (.inl s)) - 1) fun i => rename (auxDef_8010 S lead) (S.ρ i)

theorem aux_lem_16354 (S : System) (lead : S.B → S.σ) {F : Type} [Field F]
    (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) (h : S.AuxNs327 x v) (hN : S.auxDef_3065 lead x) :
    AuxNs332 (aux_sym_3602 S lead) (x ∘ (auxDef_8010 S lead).symm)
      fun s => v s.1 ∘ (auxDef_8010 S lead).symm := by
  classical
  obtain ⟨h0, aux_sym_6395, aux_sym_6589, hsum⟩ := h
  set e := auxDef_8010 S lead with he
  have heval : ∀ P : MvPolynomial (S.σ ⊕ S.ν) ℤ, aeval (x ∘ e.symm) (rename e P) = aeval x P :=
    fun P => by rw [aeval_rename]; simp [Function.comp_def]
  have h_step_19652 : ∀ (l : S.σ ⊕ S.ν) (P : MvPolynomial (S.σ ⊕ S.ν) ℤ),
      aeval (x ∘ e.symm) (pderiv (e l) (rename e P)) = aeval x (pderiv l P) :=
    fun l P => by rw [pderiv_rename e.injective, heval]
  have hlead : ∀ s : aux_sym_8496 S lead, x (.inl s.1) = 1 := fun s => by
    have h1 := hN.2 s.1
    rwa [not_not.mp s.2] at h1
  refine ⟨?_, ?_, fun s t => ?_, ?_⟩
  · rintro (s | i)
    · simp [aux_sym_3602, he, aux_eq_lem_9795, hlead]
    · simp only [aux_sym_3602, Sum.elim_inr, ← he, heval, h0]
  · set M := Matrix.of fun i j : aux_sym_8496 S lead ⊕ S.ν =>
      aeval (x ∘ e.symm) (pderiv (.inr j) (aux_sym_3602 S lead i))
    have h12 : M.toBlocks₁₂ = 0 := by
      ext s j
      simp [M, Matrix.toBlocks₁₂, aux_sym_3602, pderiv_X]
    have h_step_11541 : M.toBlocks₁₁ = 1 := by
      ext s s'
      by_cases hs : s = s'
      · subst hs
        simp [M, Matrix.toBlocks₁₁, aux_sym_3602]
      · simp [M, Matrix.toBlocks₁₁, aux_sym_3602, hs]
    have h_step_11716 : M.toBlocks₂₂ = Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i)) := by
      ext i j
      simp only [M, Matrix.toBlocks₂₂, Matrix.of_apply, aux_sym_3602, Sum.elim_inr]
      rw [← aux_eq_lem_9049 S lead j, h_step_19652]
    change M.det ≠ 0
    rw [← Matrix.fromBlocks_toBlocks M, h12, h_step_11541, h_step_11716, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_one, one_mul]
    exact aux_sym_6395
  · change v s.1 (e.symm (.inl t)) = _
    rw [he, aux_eq_lem_10089, aux_sym_6589]
    by_cases hst : s = t
    · simp [hst]
    · have hst' : s.1 ≠ t.1 := fun h => hst (Subtype.ext h)
      simp [hst, hst']
  · rintro s (s' | i)
    · simp only [aux_sym_3602, Sum.elim_inl, map_sub, pderiv_one, sub_zero, Function.comp_apply]
      rw [mvpoly_aeval_eq_lem_32 (fun l => v s.1 (e.symm l)), he, aux_eq_lem_9795, aux_sym_6589]
      simp only [ite_eq_right_iff, one_ne_zero, imp_false]
      intro hss
      have h2 := s.2
      rw [hss] at h2
      exact h2 (not_not.mp s'.2)
    · simp only [aux_sym_3602, Sum.elim_inr]
      rw [← e.sum_comp]
      simp only [Function.comp_apply, Equiv.symm_apply_apply, ← he, h_step_19652]
      exact hsum s.1 i

open Classical in
def mvpolyDef_324 {ι V F : Type} [Field F] (e : ι ≃ V) (x : ι → F) (m : ι × ι × Fin 3) :
    MvPolynomial V ℤ :=
  if x m.2.1 = 0 then 1 else X (e m.2.1)

open Classical in
def mvpolyDef_329 {ι V F : Type} [Field F] (e : ι ≃ V) (x : ι → F) (m : ι × ι × Fin 3) :
    MvPolynomial V ℤ :=
  if x m.2.1 = 0 then C ((m.2.2 : ℕ) : ℤ) else X (e m.1) + C ((m.2.2 : ℕ) : ℤ) * X (e m.2.1)

def auxDef_14121 {ι F : Type} [Field F] (x : ι → F) (m : ι × ι × Fin 3) : F :=
  x m.1 / x m.2.1 + ((m.2.2 : ℕ) : F)

def auxDef_561 {σ ι F : Type} [Field F] (x : ι → F) (v : σ → ι → F) (s : σ)
    (m : ι × ι × Fin 3) : F :=
  (v s m.1 * x m.2.1 - x m.1 * v s m.2.1) / x m.2.1 ^ 2

theorem aux_lem_3187 {ι V F : Type} [Field F] {g : ℕ} (hg : 2 ≤ g) (e : ι ≃ V)
    (x : ι → F) (m : ι × ι × Fin 3) : aux_sym_388 g (mvpolyDef_329 e x m) ∧ aux_sym_388 g (mvpolyDef_324 e x m) := by
  have hc : (m.2.2 : ℕ) ≤ 2 := Nat.le_of_lt_succ m.2.2.isLt
  have h2 : 2 ≤ 2 ^ g := hg.trans Nat.lt_two_pow_self.le
  unfold mvpolyDef_329 mvpolyDef_324
  split_ifs
  · refine ⟨mvpoly_lem_66 (hc.trans h2), ?_⟩
    simpa using mvpoly_lem_66 (ι := V) (c := 1) (h2.trans' (by norm_num))
  · exact ⟨aux_lem_8100 hg _ _ hc, mvpoly_lem_226 (by omega) _⟩

theorem aeval_ne_zero_lem_10 {ι V F : Type} [Field F] (e : ι ≃ V) (x : ι → F)
    (m : ι × ι × Fin 3) : aeval (x ∘ e.symm) (mvpolyDef_324 e x m) ≠ 0 ∧
      aeval (x ∘ e.symm) (mvpolyDef_324 e x m) * auxDef_14121 x m =
        aeval (x ∘ e.symm) (mvpolyDef_329 e x m) := by
  unfold mvpolyDef_324 mvpolyDef_329 auxDef_14121
  split_ifs with h
  · simp [h]
  · refine ⟨by simpa using h, ?_⟩
    simp
    field_simp

theorem mvpoly_aeval_lem_22 {σ ι V F : Type} [Fintype V] [Field F] (e : ι ≃ V) (x : ι → F)
    (v : σ → ι → F) (s : σ) (m : ι × ι × Fin 3) :
    aeval (x ∘ e.symm) (mvpolyDef_324 e x m) * auxDef_561 x v s m =
      ∑ l, (v s ∘ e.symm) l * (aeval (x ∘ e.symm) (pderiv l (mvpolyDef_329 e x m)) -
        aeval (x ∘ e.symm) (pderiv l (mvpolyDef_324 e x m)) * auxDef_14121 x m) := by
  unfold mvpolyDef_324 mvpolyDef_329 auxDef_14121 auxDef_561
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
      mvpoly_aeval_eq_lem_32, mvpoly_aeval_eq_lem_32]
    simp only [Function.comp_apply, Equiv.symm_apply_apply, aeval_X]
    field_simp
    ring

end aux_sym_5167.V.AuxNs391.MvpolyMatrixNs42
