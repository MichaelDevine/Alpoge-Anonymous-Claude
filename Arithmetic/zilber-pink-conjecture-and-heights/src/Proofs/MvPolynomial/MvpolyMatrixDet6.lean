import Proofs.NumberField.NumberFieldPlaceMvpoly37

noncomputable section
namespace aux_sym_5167.AuxNs395
open aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.aux_sym_5681
open MvPolynomial aux_sym_4157 Height aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)
open Fintype (card)
open aux_sym_5167.AuxNs108 (aux_sym_6738 auxDef_10386 aux_decl_136)
variable {F : Type} [Field F]

private theorem aux_sym_10023 {σ τ : Type} {g : ℕ} {f : σ → τ} (hf : Function.Injective f)
    {P : MvPolynomial σ ℤ} (h : aux_sym_388 g P) : aux_sym_388 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simpa only [coeff_rename_mapDomain f hf] using h.2

private theorem mvpoly_lem_83 {σ : Type} (g : ℕ) : aux_sym_388 g (0 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp⟩

private theorem aeval_eq_of_mvpoly_lem_245 {γ ι : Type} (c : γ → F) (x : ι → F) (f : MvPolynomial ι ℤ) :
    aux_sym_5167.V.aux_sym_636 c x (rename Sum.inr f) = aeval x f := by
  rw [aux_sym_5167.V.aux_sym_636, coe_eval₂Hom, eval₂_rename, Sum.elim_comp_inr, aeval_def, algebraMap_int_eq]

private theorem alg_hom_eq_of_mvpoly_lem_23 {γ ι : Type} (c : γ → F) (f : MvPolynomial ι ℤ) :
    subst c (rename Sum.inr f) = map (algebraMap ℤ F) f := by
  rw [subst, aeval_rename, Sum.elim_comp_inr]
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X, map_X]

private theorem mvpoly_matrix_lem_6 {γ σ : Type} {r : ℕ} (c : γ → F) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ)
    (x : σ ⊕ Fin r → F) :
    aeval x (aux_sym_343 fun i => subst c (rename Sum.inr (ρ i))) =
      (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det := by
  rw [aux_sym_343, AlgHom.map_det]
  congr 1
  ext i j
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, alg_hom_eq_of_mvpoly_lem_23, pderiv_map,
    aeval_map_algebraMap]

private theorem mvpoly_aeval_lem_26 {γ ι : Type} (c : γ → F) (x : ι → F) (l : ι) (f : MvPolynomial ι ℤ) :
    aux_sym_5167.V.aux_sym_636 c x (pderiv (Sum.inr l) (rename Sum.inr f)) = aeval x (pderiv l f) := by
  rw [pderiv_rename Sum.inr_injective, aeval_eq_of_mvpoly_lem_245]

private def mvpolyCardDef_12 (σ : Type) [Fintype σ] {r : ℕ} (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) : AuxNs455 σ r where
  γ := Empty
  c := Empty.elim
  s := card σ
  e := (Fintype.equivFin σ).symm.toEmbedding
  R := fun _ => 0
  ρ := fun i => rename Sum.inr (ρ i)

private theorem finset_mem_of_mvpoly_lem_4 {σ : Type} [Fintype σ] {r : ℕ} (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (i : σ) :
    i ∈ Finset.univ.map (mvpolyCardDef_12 σ ρ).e :=
  Finset.mem_map.2 ⟨Fintype.equivFin σ i, Finset.mem_univ _, (Fintype.equivFin σ).symm_apply_apply i⟩

theorem aux_lem_11587 : mvpolyMatrixCardDef_6 := by
  intro F _ _ σ _ _ r g ρ x v hρ hx aux_sym_6589
  obtain ⟨aux_sym_6647, h_step_4656, h_step_35907, htan⟩ := aux_sym_6589
  have : IsEmpty (mvpolyCardDef_12 σ ρ).γ := inferInstanceAs (IsEmpty Empty)
  have tangent : ∀ s, auxDef_10386 (mvpolyCardDef_12 σ ρ) Empty.elim x (v s) := fun s i => by
    rw [← htan s i]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_comm]
    exact congrArg (v s l * ·) (mvpoly_aeval_lem_26 _ x l (ρ i))
  refine ⟨mvpolyCardDef_12 σ ρ, Empty.elim, Matrix.of fun k => v ((mvpolyCardDef_12 σ ρ).e k),
    ⟨Fintype.card_eq_zero.trans_le (Nat.zero_le g), fun _ => mvpoly_lem_83 g, fun i => aux_sym_10023 Sum.inr_injective (hρ i)⟩,
    ⟨hx, fun i => (aeval_eq_of_mvpoly_lem_245 _ x (ρ i)).trans (aux_sym_6647 i), ?_, ?_, h_step_35907, tangent, ?_, ?_⟩,
    rfl, by simp only [aux_decl_136, Fintype.sum_empty, add_zero], fun i => rfl⟩
  · exact (mvpoly_matrix_lem_6 _ ρ x).trans_ne h_step_4656
  · refine ⟨fun i hi => absurd (finset_mem_of_mvpoly_lem_4 ρ i) hi, fun w hw _ => funext fun l => hw l ?_⟩
    exact finset_mem_of_mvpoly_lem_4 ρ l
  · intro i j
    simp only [Matrix.of_apply, h_step_35907, (mvpolyCardDef_12 σ ρ).e.injective.eq_iff]
  · exact fun k => ⟨tangent _, fun i hi => absurd (finset_mem_of_mvpoly_lem_4 ρ i) hi⟩

end aux_sym_5167.AuxNs395
