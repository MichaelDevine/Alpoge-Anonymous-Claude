module

public import Proofs.WittVector.WittMatrixDet25
public import Proofs.Topology.TendstoNhdsFilter25

@[expose] public section

noncomputable section
namespace aux_sym_10207.AuxNs2450
namespace AuxNs3316

open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

variable {p : ℕ} [Fact p.Prime]

theorem lin_indep_coeff_of_matrix_lem {A σ : Type} [Fintype A] (w : Matrix σ A (AuxNs265 p)) (hw : AuxNs564 w) :
    ∃ (i : σ ↪ A) (v : A → A → aux_sym_7932 p), LinearIndependent (aux_sym_7932 p) v ∧ ∀ α l, v (i α) l = (w α l).coeff 0 := by
  let r : σ → A → aux_sym_7932 p := fun α l => (w α l).coeff 0
  have hr : LinearIndependent (aux_sym_7932 p) r := hw
  have hs : LinearIndepOn (aux_sym_7932 p) id (Set.range r) := (linearIndepOn_id_range_iff hr.injective).mpr hr
  let B := Module.Basis.extend hs
  let e := B.indexEquiv (Pi.basisFun (aux_sym_7932 p) A)
  let j : σ ↪ hs.extend (Set.subset_univ _) :=
    ⟨fun α => ⟨r α, hs.subset_extend _ (Set.mem_range_self α)⟩, fun a b h => hr.injective (congrArg Subtype.val h)⟩
  refine ⟨j.trans e.toEmbedding, fun a => (e.symm a : A → aux_sym_7932 p), ?_, fun α l => ?_⟩
  · have hB := B.linearIndependent.comp e.symm e.symm.injective
    rwa [Module.Basis.coe_extend] at hB
  · simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
    rfl

theorem det_of_matrix_lin_indep_lem {A : Type} [Fintype A] [DecidableEq A] (h : Matrix A A (AuxNs265 p)) (v : A → A → aux_sym_7932 p)
    (aux_sym_6589 : LinearIndependent (aux_sym_7932 p) v) (hh : ∀ a l, (h a l).coeff 0 = v a l) : IsUnit h.det := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  have aux_sym_5060 : (WittVector.constantCoeff : AuxNs265 p →+* aux_sym_7932 p).mapMatrix h = Matrix.of v := by
    ext a l
    simp [WittVector.constantCoeff_apply, hh]
  have aux_sym_6395 : h.det.coeff 0 = (Matrix.of v).det := by
    rw [← aux_sym_5060, ← RingHom.map_det, WittVector.constantCoeff_apply]
  rw [aux_sym_6395]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp aux_sym_6589)).ne_zero

theorem matrix_det_eq_lem_65 {A : Type} [Fintype A] [DecidableEq A] (h : Matrix A A (AuxNs265 p)) (hu : IsUnit h.det) :
    Matrix.det (fun x y : Option A => Option.elim x (Option.elim y (↑hu.unit⁻¹ : AuxNs265 p) fun _ => 0)
      fun a => Option.elim y 0 (h a)) = 1 := by
  set g : Matrix (Option A) (Option A) (AuxNs265 p) := fun x y =>
    Option.elim x (Option.elim y (↑hu.unit⁻¹ : AuxNs265 p) fun _ => 0) fun a => Option.elim y 0 (h a)
  let e := Equiv.optionEquivSumPUnit.{0} A
  have hb : Matrix.reindex e e g = Matrix.fromBlocks h 0 0 (Matrix.of fun _ _ => (↑hu.unit⁻¹ : AuxNs265 p)) := by
    refine Matrix.ext fun x y => ?_
    rcases x with a | _ <;> rcases y with l | _ <;> rfl
  rw [← Matrix.det_reindex_self e, hb, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_unique (Matrix.of fun _ _ => (↑hu.unit⁻¹ : AuxNs265 p))]
  exact hu.mul_val_inv

end AuxNs3316

open AuxNs3316 in
theorem aux_lem_20725 : AuxNs3316 := by
  intro p _ A σ _ _ _ w hw
  classical
  obtain ⟨i, v, aux_sym_6589, hvw⟩ := lin_indep_coeff_of_matrix_lem w hw
  let h : Matrix A A (AuxNs265 p) := fun a l =>
    if hx : ∃ α, i α = a then w hx.choose l else WittVector.teichmuller p (v a l)
  have aux_sym_10077 : ∀ α l, h (i α) l = w α l := by
    intro α l
    simp only [h]
    split_ifs with hx
    · rw [i.injective hx.choose_spec]
    · exact absurd ⟨α, rfl⟩ hx
  have hres : ∀ a l, (h a l).coeff 0 = v a l := by
    intro a l
    by_cases hx : ∃ α, i α = a
    · obtain ⟨α, rfl⟩ := hx
      rw [aux_sym_10077, hvw]
    · simp [h, hx]
  have hu := det_of_matrix_lin_indep_lem h v aux_sym_6589 hres
  exact ⟨i, _, matrix_det_eq_lem_65 h hu, fun α => ⟨rfl, fun l => aux_sym_10077 α l⟩⟩

end aux_sym_10207.AuxNs2450
