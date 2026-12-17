import Proofs.Padic.PadicPolyMatrixEq11
import Proofs.Matrix.MatrixSubmoduleLinearMapIff16

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4230
open Matrix Set aux_sym_6671.L aux_sym_6671.aux_sym_2902

theorem top : auxDef_6280 := fun em aux_sym_4826 hu aux_sym_3546 aux_sym_7835 ne h => ⟨ne, fun S D ℓ _ y m => by
  obtain ⟨g1, g2, aux_sym_8244⟩ := (h S).1 D ℓ y m
  refine ⟨(g2 1 one_pos).imp fun s d σ f => ?_, fun s => ?_⟩
  · obtain ⟨u, a, -⟩ := d σ f
    obtain ⟨⟨g, b, -⟩, c⟩ := g1 σ u a
    refine ⟨g, ⟨u, a, b⟩, fun g' ⟨u', a', b'⟩ => ?_⟩
    have := aux_eq_lem_283 (A := 1) (B := 1) b b' fun N q => by rw [mul_one, one_mul]; exact aux_lem_4726 (c u' a' N q)
    rwa [aux_eq_lem_7853, mul_one, one_mul] at this
  obtain ⟨H, e, p⟩ := aux_sym_8244 s
  obtain ⟨j, i⟩ := em ℓ
  have pa := (h S).2 D ℓ y m j i s
  rw [show {b : aux_sym_3583 D.n ℚ | ad D.L ℝ y *ᵥ aux_sym_8218 b = 0} = D.aux_sym_5619 (D.aux_decl_364 y) from Set.ext fun _ => (aux_sym_2902.aux_sym_6501.aux_iff_lem_372 m).symm]
  rw [e] at pa ⊢
  choose 𝔥 h1 h2 using fun g : {g ∈ H | aux_sym_4569 ℓ 2 (g - 1)} => hu _ D.L (g.1.map j)
    ⟨(p _ g.2.1).1.1.map j.mapMatrix, aux_lem_29620 j (p _ g.2.1).1.2⟩ (aux_sym_4826 ℓ j _ _ g.2.2)
  have st : ∀ W, AuxNs99 (⋃ g, 𝔥 g) W ↔ AuxNs99 ((·.map j) '' {g ∈ H | aux_sym_4569 ℓ 2 (g - 1)}) W := fun W =>
    ⟨fun a => forall_mem_image.2 fun g u => (h2 ⟨g, u⟩ W).1 (fun x t => a x (mem_iUnion.2 ⟨_, t⟩)) _ rfl,
      fun a x t => (mem_iUnion.1 t).elim fun g t => (h2 g W).2 (fun _ o => a _ ⟨g, g.2, o.symm⟩) x t⟩
  have fx : ∀ a : aux_sym_3583 D.n ℚ_[ℓ], (∀ g ∈ H, g *ᵥ a = a) → ∀ x ∈ ⋃ g, 𝔥 g, x *ᵥ (j ∘ a) = 0 := fun a f x t => (mem_iUnion.1 t).elim fun g t =>
    (h1 g x t).2 _ ((aux_eq_lem_2050 j _ a).symm.trans (congrArg _ (f _ g.2.1)))
  have hd := fun b (u : b ∈ D.aux_sym_5619 (D.aux_decl_364 y)) g w => (p g w).2.2.2 b ((aux_sym_2902.aux_sym_6501.aux_iff_lem_372 m).1 u)
  have aux_sym_7755 : (fun x : aux_sym_3583 D.n ℚ => aux_sym_135 (aux_sym_8218 x)) = fun x i => (x i : ℂ) := funext fun x => funext fun i => Complex.ofReal_ratCast (x i)
  obtain ⟨aux_sym_5336, aux_sym_5555⟩ := aux_sym_3546 D y m (⋃ g, 𝔥 g) (fun x t => ⟨(mem_iUnion.1 t).elim fun g t => (h1 g x t).1,
    (Submodule.span_le (p := LinearMap.ker x.mulVecLin)).2 (forall_mem_image.2 fun b u => (congrArg (x *ᵥ ·)
      ((congrFun aux_sym_7755 b).trans (funext fun i => (map_ratCast j (b i)).symm))).trans (fx _ (hd b u) x t))⟩) fun T P a f =>
    pa T P a fun g u d => a.aux_sym_4638.2 (fun k => (st _).1 (a.aux_sym_4638.1 f k)) _ ⟨g, ⟨u, d⟩, rfl⟩
  refine ⟨fun a => ⟨fun f => aux_sym_4674.2 fun ψ => ?_, fun u g w => (Submodule.span_le (p := LinearMap.eqLocus g.mulVecLin .id)).2
    (forall_mem_image.2 fun b t => hd b t g w) u⟩, aux_sym_7835 ℓ j _ H (fun g w => ⟨(p g w).2.1, (p g w).2.2.1⟩) fun W a =>
      (aux_sym_5555 W ((st W).2 a)).imp fun W' b => ⟨b.1, (st W').1 b.2⟩⟩
  obtain ⟨r, t⟩ := j.toRatAlgHom.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 j.injective)
  have := aux_sym_5336 _ (fx a f)
  rw [aux_sym_13, aux_sym_7755] at this
  exact (congrArg (· ∈ _) (funext fun i => congrArg ψ (LinearMap.congr_fun t (a i)))).mp (aux_sym_4674.1 this (ψ ∘ₗ r))⟩

end aux_sym_6671.aux_sym_4230
