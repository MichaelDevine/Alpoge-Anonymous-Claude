module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace86

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open Module Polynomial IntermediateField Finset
open scoped IntermediateField IntermediateField.algebraAdjoinAdjoin

namespace AuxNs3357

variable {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K]

theorem aux_lem_23396 (D : Derivation k K K) {t c : K} (ht : D t = 1) (hc : D c = 0) (n : ℕ) :
    ∀ (N : ℕ) (q : Fin n → k[X]), ∑ j, (q j).natDegree = N → q ≠ 0 →
      ∑ j, aeval t (q j) * c ^ (j : ℕ) = 0 → IsAlgebraic k c := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro q hN hq hrel
  have aux_sym_2511 : ∑ j, aeval t (derivative (q j)) * c ^ (j : ℕ) = 0 := by
    have := congrArg D hrel
    simp only [map_sum, Derivation.leibniz, Derivation.map_aeval, Derivation.leibniz_pow, hc, ht, map_zero, smul_eq_mul, mul_one] at this
    simpa [mul_comm] using this
  by_cases hq' : (fun j => derivative (q j)) = 0
  · have hC : ∀ j, q j = C ((q j).coeff 0) := fun j =>
      eq_C_of_natDegree_eq_zero (derivative_eq_zero.mp (congrFun hq' j))
    obtain ⟨j₀, aux_sym_1391⟩ : ∃ j, q j ≠ 0 := by
      by_contra h; push Not at h; exact hq (funext h)
    refine ⟨∑ j : Fin n, monomial (j : ℕ) ((q j).coeff 0), fun h0 => aux_sym_1391 ?_, ?_⟩
    · have := congrArg (fun p => p.coeff (j₀ : ℕ)) h0
      simp only [finsetSum_coeff, coeff_monomial, coeff_zero] at this
      rw [Finset.sum_eq_single j₀ (fun b _ hb => by simp [Fin.val_eq_val, hb])
        (fun h => absurd (Finset.mem_univ _) h)] at this
      simp only [ite_true] at this
      rw [hC j₀, this, map_zero]
    · rw [← hrel]
      simp only [map_sum, aeval_monomial]
      refine Finset.sum_congr rfl fun j _ => ?_
      conv_rhs => rw [hC j]
      simp [aeval_C]
  · have hlt : ∑ j, (derivative (q j)).natDegree < N := by
      rw [← hN]
      obtain ⟨j₀, aux_sym_1391⟩ : ∃ j, derivative (q j) ≠ 0 := by
        by_contra h; push Not at h; exact hq' (funext h)
      refine Finset.sum_lt_sum (fun j _ => (natDegree_derivative_le _).trans (Nat.sub_le _ _))
        ⟨j₀, Finset.mem_univ _, natDegree_derivative_lt fun h => aux_sym_1391 (derivative_of_natDegree_zero h)⟩
    exact ih _ hlt _ rfl hq' aux_sym_2511

theorem alg_hom_mem_lem_16 (hK : AuxNs699 k K) (𝓑 : AuxNs143 k K) {c : K} (hc : 𝓑.D c = 0) :
    c ∈ Set.range (algebraMap k K) := by
  have : FiniteDimensional k⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have hF : IsAlgebraic k⟮𝓑.t⟯ c := Algebra.IsAlgebraic.isAlgebraic c
  obtain ⟨p, hp, hpc⟩ := (IsFractionRing.isAlgebraic_iff (Algebra.adjoin k {𝓑.t}) k⟮𝓑.t⟯ K).mpr hF
  have hcoeff : ∀ j, ∃ r : k[X], aeval 𝓑.t r = (p.coeff j : K) := fun j => by
    obtain ⟨r, hr⟩ := (Algebra.adjoin_singleton_eq_range_aeval k 𝓑.t).le (p.coeff j).2
    exact ⟨r, hr⟩
  choose q hq using hcoeff
  have hrel : ∑ j : Fin (p.natDegree + 1), aeval 𝓑.t (q j) * c ^ (j : ℕ) = 0 := by
    rw [← hpc, aeval_eq_sum_range, ← Fin.sum_univ_eq_sum_range (fun j => p.coeff j • c ^ j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hq, Algebra.smul_def]
    rfl
  have aux_sym_8036 : (fun j : Fin (p.natDegree + 1) => q j) ≠ 0 := by
    intro h
    have h1 := hq p.natDegree
    rw [show q p.natDegree = 0 from congrFun h ⟨p.natDegree, Nat.lt_succ_self _⟩, map_zero] at h1
    exact leadingCoeff_ne_zero.mpr hp (Subtype.ext (by simpa using h1.symm))
  exact hK.2 c (aux_lem_23396 𝓑.D 𝓑.fld_969 hc _ _ _ rfl aux_sym_8036 hrel)

section Wronskian
variable {k K : Type} [Field k] [Field K] [Algebra k K] (D : Derivation k K K)

theorem lin_indep_sum_eq_zero_of_alg_hom_lem (hD : ∀ c, D c = 0 → c ∈ Set.range (algebraMap k K)) :
    ∀ (n : ℕ) (f : Fin n → K), LinearIndependent k f → ∀ γ : Fin n → K,
      (∀ m < n, ∑ b, γ b * (⇑D)^[m] (f b) = 0) → γ = 0 := by
  intro n
  induction n with
  | zero => intro f _ γ _; exact funext fun b => b.elim0
  | succ n ih =>
  intro f hf γ hγ
  have hf₀ : LinearIndependent k (f ∘ Fin.castSucc) := hf.comp _ (Fin.castSucc_injective n)
  by_cases hlast : γ (Fin.last n) = 0
  · have h₀ : γ ∘ Fin.castSucc = 0 := ih _ hf₀ _ fun m hm => by
      have := hγ m (Nat.lt_succ_of_lt hm)
      rwa [Fin.sum_univ_castSucc, hlast, zero_mul, add_zero] at this
    funext b
    refine Fin.lastCases hlast (fun b => congrFun h₀ b) b
  · exfalso
    set δ : Fin (n + 1) → K := fun b => γ b * (γ (Fin.last n))⁻¹ with hδ
    have hδ₁ : δ (Fin.last n) = 1 := mul_inv_cancel₀ hlast
    have h_step_44644 : ∀ m < n + 1, ∑ b, δ b * (⇑D)^[m] (f b) = 0 := fun m hm => by
      simp only [hδ, mul_right_comm _ (γ (Fin.last n))⁻¹, ← Finset.sum_mul, hγ m hm, zero_mul]
    have aux_sym_2511 : ∀ m < n, ∑ b, D (δ b) * (⇑D)^[m] (f b) = 0 := fun m hm => by
      have h1 := congrArg D (h_step_44644 m (Nat.lt_succ_of_lt hm))
      have h2 := h_step_44644 (m + 1) (Nat.succ_lt_succ hm)
      simp only [map_sum, Derivation.leibniz, smul_eq_mul, map_zero, Finset.sum_add_distrib] at h1
      simp only [Function.iterate_succ_apply'] at h2
      rw [h2, zero_add] at h1
      simpa [mul_comm] using h1
    have h_step_2693 : (fun b => D (δ b)) ∘ Fin.castSucc = 0 := ih _ hf₀ _ fun m hm => by
      have := aux_sym_2511 m hm
      rwa [Fin.sum_univ_castSucc, hδ₁, Derivation.map_one_eq_zero, zero_mul, add_zero] at this
    have hconst : ∀ b, D (δ b) = 0 := fun b =>
      Fin.lastCases (by rw [hδ₁, Derivation.map_one_eq_zero]) (fun b => congrFun h_step_2693 b) b
    choose a ha using fun b => hD _ (hconst b)
    have hsum : ∑ b, a b • f b = 0 := by
      have := h_step_44644 0 (Nat.succ_pos n)
      simp only [Function.iterate_zero, id] at this
      rw [← this]
      exact Finset.sum_congr rfl fun b _ => by rw [Algebra.smul_def, ha]
    have := Fintype.linearIndependent_iff.mp hf a hsum (Fin.last n)
    rw [← ha, this, map_zero] at hδ₁
    exact zero_ne_one hδ₁

theorem matrix_det_ne_zero_of_lin_indep_lem (hD : ∀ c, D c = 0 → c ∈ Set.range (algebraMap k K)) {n : ℕ} (f : Fin n → K)
    (hf : LinearIndependent k f) : (Matrix.of fun m b : Fin n => (⇑D)^[m] (f b)).det ≠ 0 := by
  intro h
  obtain ⟨v, aux_sym_6589, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  refine aux_sym_6589 (lin_indep_sum_eq_zero_of_alg_hom_lem D hD n f hf v fun m hm => ?_)
  have := congrFun hmul ⟨m, hm⟩
  simpa [Matrix.mulVec, dotProduct, mul_comm] using this

variable {L : Type} [Field L] [Algebra k L] (pd : Derivation k L L) (x : K →ₐ[k] L)

theorem aux_eq_lem_3451 (hx : ∀ f, pd (x f) = x (D f)) (m : ℕ) (f : K) : (⇑pd)^[m] (x f) = x ((⇑D)^[m] f) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hx]

theorem sum_eq_of_finset_lem_65 {ι : Type} (s : Finset ι) (γ y : ι → L) (hγ : ∀ b, pd (γ b) = 0) (m : ℕ) :
    (⇑pd)^[m] (∑ b ∈ s, γ b * y b) = ∑ b ∈ s, γ b * (⇑pd)^[m] (y b) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply', ih, map_sum, Derivation.leibniz, hγ, smul_eq_mul, mul_zero, add_zero]

theorem aux_eq_zero_lem_11 (hD : ∀ c, D c = 0 → c ∈ Set.range (algebraMap k K))
    (hx : ∀ f, pd (x f) = x (D f)) {ι : Type} [Fintype ι] (f : ι → K) (hf : LinearIndependent k f) (γ : ι → L)
    (hγ : ∀ b, pd (γ b) = 0) (hsum : ∑ b, γ b * x (f b) = 0) : γ = 0 := by
  set e := Fintype.equivFin ι
  have aux_sym_6395 := matrix_det_ne_zero_of_lin_indep_lem D hD (f ∘ e.symm) (hf.comp _ e.symm.injective)
  have hdet' : ((Matrix.of fun m b : Fin (Fintype.card ι) => (⇑D)^[m] ((f ∘ e.symm) b)).map x).det ≠ 0 := by
    intro h0
    apply aux_sym_6395
    apply x.toRingHom.injective
    rw [RingHom.map_det, map_zero]
    exact h0
  have aux_sym_6589 := Matrix.eq_zero_of_mulVec_eq_zero hdet' (v := γ ∘ e.symm) (funext fun m => by
    have h1 : ∑ b, γ b * x (f b) = ∑ b, (γ ∘ e.symm) b * x ((f ∘ e.symm) b) :=
      (e.symm.sum_comp (fun b => γ b * x (f b))).symm
    have h2 := sum_eq_of_finset_lem_65 pd Finset.univ (γ ∘ e.symm) (fun b => x ((f ∘ e.symm) b)) (fun b => hγ _) m
    rw [← h1, hsum, Function.iterate_fixed (map_zero pd)] at h2
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, Pi.zero_apply]
    rw [h2]
    exact Finset.sum_congr rfl fun b _ => by rw [aux_eq_lem_3451 D pd x hx, mul_comm])
  funext b
  simpa using congrFun aux_sym_6589 (e b)

end Wronskian

section h_step_22916
variable {L : Type} [Field L]

def aux_sym_391 {k : Type} [CommRing k] [Algebra k L] (pd : Derivation k L L) : Subfield L where
  carrier := {x | pd x = 0}
  mul_mem' {a b} ha hb := by simp_all [Derivation.leibniz]
  one_mem' := Derivation.map_one_eq_zero pd
  add_mem' ha hb := by simp_all
  zero_mem' := map_zero pd
  neg_mem' ha := by simp_all
  inv_mem' a ha := by simp_all [Derivation.leibniz_inv]

variable {n : Type} [Fintype n] [DecidableEq n]

theorem det_lem_55 (S : Subfield L) (A : Matrix n n L) (h : ∀ a b, A a b ∈ S) : A.det ∈ S := by
  set B : Matrix n n S := Matrix.of fun a b => ⟨A a b, h a b⟩
  have e : A.det = S.subtype B.det := by rw [RingHom.map_det]; rfl
  rw [e]
  exact B.det.2

theorem aux_lem_242 (S : Subfield L) (A : Matrix n n L) (h : ∀ a b, A a b ∈ S) (a b : n) : A⁻¹ a b ∈ S := by
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', Matrix.adjugate_apply]
  refine mul_mem (S.inv_mem (det_lem_55 S A h)) (det_lem_55 S _ fun c d => ?_)
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    exacts [S.one_mem, S.zero_mem]
  · exact h _ _

theorem matrix_det_eq_lem_15 (A : Matrix n n L) (v : n → L) (a : n) :
    Matrix.mulVec A⁻¹ v a = (A.det)⁻¹ * (A.updateCol a v).det := by
  rw [Matrix.inv_def, Matrix.smul_mulVec, Pi.smul_apply, ← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply,
    Ring.inverse_eq_inv', smul_eq_mul]

end h_step_22916

section Power
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : AuxNs143 k K} {M : Type} [DecidableEq M]
  (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ M))

theorem iff_of_derivation_lem_8 {pd : Derivation k P.L P.L} {x : P.L} : x ∈ aux_sym_391 pd ↔ pd x = 0 := Iff.rfl

def aux_sym_288 (e : 𝓑.AuxNs73 → M) : Matrix 𝓑.AuxNs73 𝓑.AuxNs73 P.L := Matrix.of fun b c => aux_sym_317 P (.inr (e c)) b

theorem det_ne_zero_of_lin_indep_lem_2 (h_step_21301 : derivationMatrixDetDef_22) (hs : LinearIndependent k 𝓑.s) (e : 𝓑.AuxNs73 ↪ M) :
    (aux_sym_288 P e).det ≠ 0 := by
  have := h_step_21301 k K 𝓑.D (𝓑.AuxNs73 ⊕ M) 𝓑.AuxNs73 P (e.trans Function.Embedding.inr) 𝓑.s hs
  rw [← Matrix.det_transpose]
  exact this

theorem aux_mem_lem_1559 {p q : M} (hpq : p ≠ q) (b : 𝓑.AuxNs73) : aux_sym_317 P (.inr q) b ∈ aux_sym_391 (P.pd (.inr p)) := by
  rw [iff_of_derivation_lem_8, aux_sym_317, P.fld_2950]
  simp [hpq]

variable (j : 𝓑.AuxNs73 ↪ M)

theorem aux_mem_lem_1353 {p q : M} (hp : p ∉ Set.range j) (hpq : p ≠ q) (a : 𝓑.AuxNs73) :
    aux_sym_5765 P j a q ∈ aux_sym_391 (P.pd (.inr p)) := by
  have hA : ∀ b c, aux_sym_288 P j b c ∈ aux_sym_391 (P.pd (.inr p)) :=
    fun b c => aux_mem_lem_1559 P (fun h => hp ⟨c, h.symm⟩) b
  exact sum_mem fun b _ => mul_mem (aux_lem_242 _ (aux_sym_288 P j) hA a b) (aux_mem_lem_1559 P hpq b)

theorem aux_mem_lem_2318 {p : M} (hp : p ∉ Set.range j) (a b : 𝓑.AuxNs73) :
    matrixDef_7 P j a b ∈ aux_sym_391 (P.pd (.inr p)) :=
  aux_lem_242 _ (aux_sym_288 P j) (fun b c => aux_mem_lem_1559 P (fun h => hp ⟨c, h.symm⟩) b) a b

theorem ne_zero_of_lin_indep_lem_5 (h_step_21301 : derivationMatrixDetDef_22) (hs : LinearIndependent k 𝓑.s) (a : 𝓑.AuxNs73) {i : M}
    (hi : i ∉ Set.range j) : aux_sym_5765 P j a i ≠ 0 := by
  have hinj : Function.Injective (Function.update j a i) := fun x y hxy => by
    by_cases hx : x = a <;> by_cases hy : y = a <;>
      simp only [Function.update_apply, hx, hy, ite_true, ite_false] at hxy
    · exact hx.trans hy.symm
    · exact absurd ⟨y, hxy.symm⟩ hi
    · exact absurd ⟨x, hxy⟩ hi
    · exact j.injective hxy
  have hcol : (aux_sym_288 P j).updateCol a (aux_sym_317 P (.inr i)) = aux_sym_288 P (Function.update j a i) := by
    ext b c
    by_cases h : c = a
    · subst h; simp [aux_sym_288]
    · simp [aux_sym_288, Function.update_apply, h]
  change Matrix.mulVec (aux_sym_288 P j)⁻¹ (aux_sym_317 P (.inr i)) a ≠ 0
  rw [matrix_det_eq_lem_15, hcol]
  exact mul_ne_zero (inv_ne_zero (det_ne_zero_of_lin_indep_lem_2 P h_step_21301 hs j))
    (det_ne_zero_of_lin_indep_lem_2 P h_step_21301 hs ⟨_, hinj⟩)

theorem aux_sym_2929 {p o : M} (a₀ a : 𝓑.AuxNs73) {i : M} (hp : p ∉ Set.range j) (hpo : p ≠ o) (hpi : p ≠ i) :
    aux_sym_177 P j o a₀ a i ∈ aux_sym_391 (P.pd (.inr p)) :=
  div_mem (div_mem (aux_mem_lem_1353 P j hp hpi a) (aux_mem_lem_1353 P j hp hpo a))
    (div_mem (aux_mem_lem_1353 P j hp hpi a₀) (aux_mem_lem_1353 P j hp hpo a₀))

end Power
end AuxNs3357

open AuxNs3357 in
theorem aux_lem_32074 : AuxNs3357 := by
  intro h_step_49295 h_step_21301 k K _ _ _ _ hK 𝓑 M _ P j
  have hs := (h_step_49295 k K 𝓑).1
  have aux_sym_6589 : ∀ a, ∀ i ∉ Set.range j, aux_sym_5765 P j a i ≠ 0 := fun a i hi => ne_zero_of_lin_indep_lem_5 P j h_step_21301 hs a hi
  refine ⟨aux_sym_6589, fun o ho a₀ a₁ aux_sym_3145 i hi => ⟨?_, fun i' hi' hii' =>
    aux_sym_2929 P j a₀ a₁ (fun h => hi' (Or.inr h)) (fun h => hi' (Or.inl h)) hii'⟩⟩
  have h_step_8510 : i ≠ o := fun h => hi (Or.inl h)
  have hij : i ∉ Set.range j := fun h => hi (Or.inr h)
  refine div_ne_zero (fun h0 => ?_) (aux_sym_6589 a₀ i hij)
  set ρ := aux_sym_177 P j o a₀ a₁ i * (aux_sym_5765 P j a₁ o / aux_sym_5765 P j a₀ o) with h_step_44124
  have hρ : ρ ∈ aux_sym_391 (P.pd (.inr i)) :=
    mul_mem h0 (div_mem (aux_mem_lem_1353 P j hij h_step_8510 a₁) (aux_mem_lem_1353 P j hij h_step_8510 a₀))
  have h_step_39170 : aux_sym_5765 P j a₁ i = ρ * aux_sym_5765 P j a₀ i := by
    rw [h_step_44124, aux_sym_177]
    field_simp [aux_sym_6589 a₀ o ho, aux_sym_6589 a₁ o ho, aux_sym_6589 a₀ i hij]
  have hγ := aux_eq_zero_lem_11 𝓑.D (P.pd (.inr i)) (P.x (.inr i))
    (fun c hc => alg_hom_mem_lem_16 hK 𝓑 hc) (fun f => by simp [P.fld_2950]) 𝓑.s hs
    (fun b => matrixDef_7 P j a₁ b - ρ * matrixDef_7 P j a₀ b)
    (fun b => sub_mem (aux_mem_lem_2318 P j hij a₁ b) (mul_mem hρ (aux_mem_lem_2318 P j hij a₀ b))) (by
      simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      exact sub_eq_zero.mpr h_step_39170)
  have aux_sym_10077 : ∀ b, (aux_sym_288 P j)⁻¹ a₁ b = ρ * (aux_sym_288 P j)⁻¹ a₀ b := fun b => sub_eq_zero.mp (congrFun hγ b)
  have hI := Matrix.nonsing_inv_mul (aux_sym_288 P j) (isUnit_iff_ne_zero.mpr (det_ne_zero_of_lin_indep_lem_2 P h_step_21301 hs j))
  have e1 := congrFun (congrFun hI a₁) a₁
  have e0 := congrFun (congrFun hI a₀) a₁
  simp only [Matrix.mul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne aux_sym_3145, aux_sym_10077, mul_assoc,
    ← Finset.mul_sum] at e1 e0
  rw [e0, mul_zero] at e1
  exact zero_ne_one e1
end AuxNs3019.AuxNs6255
