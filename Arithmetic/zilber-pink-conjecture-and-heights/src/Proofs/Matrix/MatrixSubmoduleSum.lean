import Proofs.MvPolynomial.MvpolyMatrixDet202
import Proofs.MvPolynomial.MvpolyPolyMatrixDefs2
import Proofs.Matrix.MatrixDetFinrankIff2
import Proofs.Matrix.MatrixDetTraceEq3
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5566.aux_sym_10
open Matrix aux_sym_6671.L
theorem aux_lem_22432 (base : auxDef_369) (alg : auxDef_9491) (aux_sym_6313 : aux_sym_122) (lv : F.aux_sym_3085) (aux_sym_3939 : F.compactDef_3) (aux_sym_5655 : F.AuxNs5713) (aux_sym_9828 : aux_sym_2902.auxDef_11408) : aux_sym_9564 := by
  intro D M K _ _ M0 aux_sym_6833 W hW b a ha
  have aux_sym_838 : 0 < 3 * M := by omega
  have aux_sym_3308 := dvd_mul_right 3 M
  obtain ⟨r, θ, 𝒯, hb⟩ := base D (3 * M) aux_sym_838 aux_sym_3308
  obtain ⟨⟨U₀, c1, c2, aux_sym_10146⟩, -⟩ := aux_sym_9828 D
  obtain rfl : U₀ = ⊤ := by
    rw [show D.aux_sym_5619 U₀ = ⊥ from (Submodule.eq_bot_iff _).2 fun a h => aux_sym_6833 a ((c2 a).1 h)] at c1
    exact eq_top_of_isCompl_bot c1
  have t0 := (aux_sym_10146 _ (mem_connectedComponentIn D.mem)).1
  have A := fun U y h => (alg D _ _ θ 𝒯 aux_sym_838 aux_sym_3308 hb U y h).1
  have X := A ⊤ _ t0.1
  obtain ⟨B, h, U, -, aux_sym_6691, ⟨y, aux_sym_2778, y2⟩, aux_sym_9087, -, aux_sym_4226, aux_sym_3940⟩ := aux_sym_6313 D _ _ θ 𝒯 aux_sym_838 aux_sym_3308 hb _ X
  obtain ⟨_, -, z, aux_sym_7014, -⟩ := aux_sym_9087 y aux_sym_2778 y2
  obtain ⟨t1, t2⟩ := aux_sym_4226 z aux_sym_7014
  have sub := (X.2.2 _ _ ⟨{h}, Set.singleton_subset_iff.2 aux_sym_6691, rfl⟩ (A U z t1.1).1 fun x hx => by
    by_cases e : h x = 0
    · obtain ⟨T, -, f⟩ := X.1
      exact Or.inl ⟨(f.le hx).1, by rintro _ rfl; exact e⟩
    · obtain ⟨γ, g, x', p, q⟩ := aux_sym_9087 x hx e
      exact Or.inr ⟨γ, g, x', t2 p, q⟩).resolve_left fun s => y2 ((s aux_sym_2778).2 h rfl)
  obtain ⟨γ, g1, g2⟩ := (aux_sym_3939 D U z t1.1).2 (3 * M) ⊤ _ t0.1 fun x hx => sub ⟨1, one_mem _, x, hx, by
    rw [show aux_sym_47 1 x = aux_sym_7426 ℝ 1 *ᵥ x from rfl, aux_eq_lem_9070, one_mulVec]⟩
  have top := ((aux_sym_5655 D ⊤ _).2 t0).2.2 U z t1.1 fun x hx => by
    obtain ⟨x', p, q⟩ := g2 (show aux_sym_47 γ x ∈ D.aux_sym_179 ⊤ D.y₀ from ⟨(((lv D _).1 γ).1 g1).1.2.le ⟨x, hx.1, rfl⟩, aux_lem_29828⟩)
    have q : aux_sym_7426 ℝ γ⁻¹ *ᵥ aux_sym_7426 ℝ γ *ᵥ x' = aux_sym_7426 ℝ γ⁻¹ *ᵥ aux_sym_7426 ℝ γ *ᵥ x := congrArg (aux_sym_7426 ℝ γ⁻¹ *ᵥ ·) q
    rw [mulVec_mulVec, mulVec_mulVec, (aux_eq_lem_10532 γ).2, one_mulVec, one_mulVec] at q
    rwa [← q]
  rw [ad, sum_mulVec]
  refine sum_mem fun i _ => ?_
  obtain ⟨m, c, β, p, e⟩ := aux_sym_3940 (Pi.single i 1) (top trivial)
  have : (D.L.c i).map (Int.cast : ℤ → K) = ∑ j, (c j : K) • ((β j).1.map (Int.cast : ℤ → K) - 1) := by
    ext s t
    rw [show ad D.L ℚ (Pi.single i 1) = (D.L.c i).map (Int.cast : ℤ → ℚ) by simp [ad, Pi.single_apply]] at e
    have := congrArg (fun A : aux_sym_5046 D.n ℚ => (A s t : K)) e
    by_cases f : s = t <;> simpa [Matrix.sum_apply, f] using this
  rw [smul_mulVec, this, sum_mulVec]
  refine W.smul_mem _ (sum_mem fun j _ => ?_)
  rw [smul_mulVec, sub_mulVec, one_mulVec]
  obtain ⟨aux_sym_1323, aux_sym_1492⟩ := ((lv D _).1 _).1 (p j).1
  exact W.smul_mem _ (sub_mem (hW _ (((lv D M).1 _).2 ⟨aux_sym_1323, fun s t => (Int.natCast_dvd_natCast.2 (dvd_mul_left M 3)).trans (aux_sym_1492 s t)⟩) a ha) ha)

end aux_sym_6671.aux_sym_5566.aux_sym_10
