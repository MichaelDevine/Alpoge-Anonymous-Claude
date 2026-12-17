import Proofs.MvPolynomial.MvpolyMatrixRingHomEq22
import Proofs.Matrix.MatrixSubmoduleLinearMapIff16

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2902.AuxStruct26
open Matrix Module aux_sym_6671.L aux_sym_6671.AuxStruct54
open aux_sym_9078.F (aux_sym_4243 aux_sym_4014)
open aux_sym_6671.aux_sym_2902.aux_sym_6501 (aux_iff_lem_372 aux_lem_26092)
variable {D D' E : AuxStruct54} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} {y : aux_sym_3583 D.n ℝ} {y' : aux_sym_3583 D'.n ℝ}

theorem linear_map_iff_lem_12 : D.aux_sym_3590 y ↔ y ∈ D.X ∧ ∀ φ : ℝ →ₗ[ℚ] ℚ, aux_sym_8701 D y (φ ∘ y) := and_congr_right fun h => by
  refine ⟨fun c φ => (aux_iff_lem_372 h).1 (aux_iff_lem_1823.2 fun x a => Submodule.span_eq_bot.1 c _ ⟨x, a, _, aux_lem_33201.1 (aux_lem_32166 h).2.2 φ, rfl⟩),
    fun c => Submodule.span_eq_bot.2 ?_⟩
  rintro _ ⟨x, a, z, b, rfl⟩
  have : D.aux_decl_364 y ≤ D.aux_sym_5619 (D.aux_decl_364 y) := sInf_le ⟨fun z b w c => aux_iff_lem_1823.2 fun x a => by
    rw [aux_sym_211, aux_iff_lem_1823.1 b x a, aux_iff_lem_1823.1 c x a, aux_eq_zero_lem_1359, zero_mulVec, mulVec_zero, add_zero], aux_lem_33201.2 fun φ => (aux_iff_lem_372 h).2 (c φ)⟩
  exact aux_iff_lem_1823.1 (this b) x a
theorem aux_iff_lem_1638 (h : auxDef_688 e) : E.aux_sym_3590 (aux_sym_297 e y y') ↔ D.aux_sym_3590 y ∧ D'.aux_sym_3590 y' := by
  simp only [linear_map_iff_lem_12, h.2.1, aux_lem_28665, aux_iff_lem_1624 h, forall_and]
  exact and_and_and_comm
theorem aux_lem_6553 (aux_sym_1524 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (aux_sym_1033 : F.auxDef_6035) (aux_sym_9575 : F.AuxNs4347) (C : D.AuxNs171) {M : ℕ} (p : 0 < M) (d : 3 ∣ M) (h : D.aux_sym_3590 y) (i j) :
    C.θ M y i / C.θ M y j ∈ aux_sym_4014 := by
  have c : Countable aux_sym_4014 := ((Algebraic.countable ℚ ℂ).mono fun x (a : x ∈ aux_sym_4014) => mem_algebraicClosure_iff.1 a).to_subtype
  have a : _ ∈ algebraicClosure (algebraicClosure ℚ ℂ) ℂ := mem_algebraicClosure_iff.2 ((aux_sym_1524 aux_sym_4014 c).2.1 (C.θ M y i / C.θ M y j)
    (((aux_sym_1033 D).1.image fun z => C.θ M z i / C.θ M z j).mono (by
      rintro _ ⟨σ, s, rfl⟩
      obtain ⟨a, b⟩ := C.ex M σ p d (s _ (mem_algebraicClosure_iff.2 (C.base M p d).2))
      obtain ⟨z, u, m, k⟩ := a y h.1
      exact ⟨z, (aux_sym_9575 D C σ y z u m h).1, (aux_lem_26092 (b _ _ _ m k).2.2 i j).trans (map_div₀ σ _ _).symm⟩)))
  rw [algebraicClosure.algebraicClosure_eq_bot, IntermediateField.mem_bot] at a
  obtain ⟨z, a⟩ := a
  exact a ▸ z.2
theorem aux_mem_lem_327 (aux_sym_5791 : F.aux_sym_10759) (aux_sym_9088 : F.AuxNs5361) (aux_sym_1033 : F.auxDef_6035) {U : aux_sym_5898 D.n} (o : D.aux_sym_5787 U y) (c : D.aux_sym_3590 y) :
    D.aux_sym_179 U y ⊆ closure {x ∈ D.aux_sym_179 U y | D.aux_sym_3590 x} := by
  obtain ⟨a, b⟩ := (aux_sym_9088 D U y).2 o
  rw [((aux_sym_1033 D).2.1 y c.1).1 c] at b
  rw [((aux_sym_5791 D U y o).2.1 _ (aux_lem_4423 a) fun x s => ⟨s.1, aux_sym_122.aux_sym_7129 le_sup_left s.2⟩).2 (by omega)]
  intro x s
  rw [← aux_sym_122.aux_eq_lem_15017 s.2]
  exact (aux_sym_1033 D).2.2 _ x (((aux_sym_9088 D _ y).1 a).1 x s)

theorem aux_decl_55 (aux_sym_1524 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (aux_sym_3657 : aux_sym_9078.F.aux_sym_5953) (aux_sym_5791 : F.aux_sym_10759) (aux_sym_9088 : F.AuxNs5361) (aux_sym_1033 : F.auxDef_6035) (aux_sym_9575 : F.AuxNs4347) (ho : AuxStruct23.complexContinuousNormDef_2) (base : auxDef_369)
    (aux_sym_1389 : auxDef_4396) (alg : auxDef_9491) (aux_sym_9240 : auxDef_3615) (aux_sym_2096 : auxDef_9101) : auxDef_5371 := by
  intro D D' E e h C C' M U α G y y₁ p d r g
  have t := (((aux_sym_2096 D D' E e h).2.2 U α G g).2.2 y y₁).2 r
  have k := aux_sym_9240 D D' E e h M _ _ _ _ _ _ p d (C.base M p d).1 (C'.base M p d).1
  obtain ⟨s, θ, 𝒯, b⟩ := base E M p d
  have z := fun W => (aux_sym_1389 E M _ θ 𝒯 p d b W).trans (k W)
  obtain ⟨⟨a1, a2, a3⟩, -⟩ := alg E M _ θ 𝒯 p d b G _ t.1
  refine ⟨⟨(z _).1 a1, a2, fun Y Z i j => a3 Y Z ((z _).2 i) ((z _).2 j)⟩, fun c c' => (aux_sym_3657 _ _ E.X _).2 _ _
    {x ∈ E.aux_sym_179 G (aux_sym_297 e y y₁) | E.aux_sym_3590 x} (fun x a => aux_sym_122.subset_of_subgroup_lem_4 _ _ a.1) (fun x a => ?_) fun f hf aux_sym_1305 => ?_⟩
  · obtain ⟨x, x', rfl⟩ := aux_eq_lem_12433 e x
    obtain ⟨m, m'⟩ := (aux_iff_lem_1638 h).1 a.2
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ((C.base M p d).1.model.ne x m.1)
    obtain ⟨j, hj⟩ := Function.ne_iff.1 ((C'.base M p d).1.model.ne x' m'.1)
    simp only [aux_sym_9078.F.aux_sym_138, aux_eq_lem_13905, mul_div_mul_comm]
    exact ⟨fun q => mul_ne_zero hi hj (congrFun q (i, j)), fun _ _ =>
      mul_mem (aux_lem_6553 aux_sym_1524 aux_sym_1033 aux_sym_9575 C p d m _ _) (aux_lem_6553 aux_sym_1524 aux_sym_1033 aux_sym_9575 C' p d m' _ _)⟩
  · obtain ⟨⟨S, s1, s2⟩, o⟩ := (k {x ∈ E.X | f x = 0}).2 ⟨{f}, Set.singleton_subset_iff.2 hf, by simp⟩
    rintro _ ⟨γ, a, x, b, rfl⟩
    exact (o.subset ⟨γ, a, x, s2.symm.subset ⟨b.1, fun q hq => Set.EqOn.of_subset_closure (g := fun _ => 0)
      (fun w m => (s2.subset ⟨m.1.1, aux_sym_1305 w m⟩).2 q hq) (((ho E).2.1 q (s1 hq).1).1.mono fun _ => And.left) continuousOn_const
      (fun _ => And.left) (aux_mem_lem_327 aux_sym_5791 aux_sym_9088 aux_sym_1033 t.1 ((aux_iff_lem_1638 h).2 ⟨c, c'⟩)) b⟩, rfl⟩).2

end aux_sym_6671.aux_sym_2902.AuxStruct26
