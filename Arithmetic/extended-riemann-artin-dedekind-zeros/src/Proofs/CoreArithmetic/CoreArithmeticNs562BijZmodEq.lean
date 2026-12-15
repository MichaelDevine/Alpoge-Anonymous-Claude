module
public import Proofs.CoreArithmetic.CoreArithmeticNs562Lam
public import Proofs.CoreArithmetic.CoreArithmeticNs562CoreArithmeticEq
public import Proofs.CoreArithmetic.FieldZmodEq1158

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace AnalyticZeroFree.Field.CoreArithmeticNs562
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : CoreArithmeticNs3528 b c)

theorem bij_zmod_eq_lem {j : ℕ} (hj : j < G.N) : MatrixLinearNs1134 (top G j) := by
  classical
  let combinatoricsGraphDef_306 : Fin G.N := ⟨j, hj⟩
  have h1 := (convex_measure_iff_lem_102 (E := fun ω (k : Fin G.n) => G.X k ω)
    (E' := fun ω => (G.Z ω, G.R ω, fun i : Fin G.N => (G.CoreArithmeticNs286 i ω, G.MatrixLinearNs332 i ω)))).mp G.deriv_norm_eventually_lem
  have h2 := (convex_measure_iff_lem_102 (E := G.Z)
    (E' := fun ω => (G.R ω, fun i : Fin G.N => (G.CoreArithmeticNs286 i ω, G.MatrixLinearNs332 i ω)))).mp h1.2.1
  have h3 := (convex_measure_iff_lem_102 (E := G.R) (E' := fun ω (i : Fin G.N) => (G.CoreArithmeticNs286 i ω, G.MatrixLinearNs332 i ω))).mp h2.2.1
  have hW : MatrixLinearNs1134 fun ω => (G.CoreArithmeticNs286 j ω, G.MatrixLinearNs332 j ω) :=
    ((convex_measure_iff_lem_316 (E := fun (i : Fin G.N) ω => (G.CoreArithmeticNs286 i ω, G.MatrixLinearNs332 i ω))).mp h3.2.1).1 combinatoricsGraphDef_306
  have h_le_hyp_4652 : Indep (fun ω (k : Fin G.n) => G.X k ω) (fun ω => (G.CoreArithmeticNs286 j ω, G.MatrixLinearNs332 j ω)) :=
    h1.2.2.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _) (fun ω ω' h => congrArg (fun p => p.2.2 combinatoricsGraphDef_306) h)
  have hP : MatrixLinearNs1134 fun ω => ((fun k : Fin G.n => G.X k ω), (G.CoreArithmeticNs286 j ω, G.MatrixLinearNs332 j ω)) :=
    convex_measure_iff_lem_102.mpr ⟨h1.1, hW, h_le_hyp_4652⟩
  have hQ : MatrixLinearNs1134 fun ω => (((fun k : Fin G.n => G.X k ω), G.MatrixLinearNs332 j ω), G.CoreArithmeticNs286 j ω) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hP
      ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm)
  obtain ⟨h_step_hyp_45456, -, h_step_hyp_26658⟩ := convex_measure_iff_lem_102.mp hQ
  have hXZ : MatrixLinearNs1134 fun ω => ((fun k : Fin G.n => G.X k ω), G.Z ω) :=
    convex_measure_iff_lem_102.mpr ⟨h1.1, h2.1, h1.2.2.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _) (fun ω ω' h => congrArg Prod.fst h)⟩
  obtain ⟨g, hg⟩ := conj' hXZ.1 h_step_hyp_45456.1 (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17486 hXZ h_step_hyp_45456)
  have h_le_hyp_11190 : ∀ ω, ∀ k < G.n, G.X k (g.1.symm ω) = G.X k ω := fun ω k hk =>
    congrFun (congrArg Prod.fst (congrFun hg ω)) ⟨k, hk⟩
  have h_lt_hyp_1028 : ∀ ω, G.Z (g.1.symm ω) = G.MatrixLinearNs332 j ω := fun ω => congrArg Prod.snd (congrFun hg ω)
  have val_fld_4140 : ∀ ω, lam G (g.1.symm ω) = lam G ω := fun ω =>
    Finset.sum_congr rfl fun k hk => by rw [h_le_hyp_11190 ω k (Finset.mem_range.mp hk)]
  have hB := G.core_arithmetic_le_lem_5482 (Nat.zero_le _)
  have hB' : (fun ω => zmodDef_370 b (G.M 0) (G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 ω)) =
      fun ω => zmodDef_370 b (G.M 0) (lam G ω + (G.S : 𝓞 L) * core_arithmetic_iff_lem_206 b (G.Z ω)) :=
    funext fun ω => by rw [core_arithmetic_eq_lem_10658 G ω, zmod_eq_lem_198]
  rw [hB'] at hB
  have hT : MatrixLinearNs1134 fun ω => zmodDef_370 b (G.M 0) (lam G ω + (G.S : 𝓞 L) * core_arithmetic_iff_lem_206 b (G.MatrixLinearNs332 j ω)) := by
    have h := hB.convex_measure_eq_lem_1760 g
    have he : convex_measure_eq_lem_1760 g (fun ω => zmodDef_370 b (G.M 0) (lam G ω + (G.S : 𝓞 L) * core_arithmetic_iff_lem_206 b (G.Z ω))) =
        fun ω => zmodDef_370 b (G.M 0) (lam G ω + (G.S : 𝓞 L) * core_arithmetic_iff_lem_206 b (G.MatrixLinearNs332 j ω)) := by
      funext ω
      show zmodDef_370 b (G.M 0) (lam G (g.1.symm ω) + (G.S : 𝓞 L) * core_arithmetic_iff_lem_206 b (G.Z (g.1.symm ω))) = _
      rw [val_fld_4140, h_lt_hyp_1028]
    rwa [he] at h
  have h_step_hyp_51326 : Indep (fun ω => zmodDef_370 b (G.M 0) (lam G ω + (G.S : 𝓞 L) * core_arithmetic_iff_lem_206 b (G.MatrixLinearNs332 j ω))) (G.CoreArithmeticNs286 j) :=
    h_step_hyp_26658.mono (fun ω ω' h => by
      have hx : ∀ k < G.n, G.X k ω = G.X k ω' := fun k hk => congrFun (congrArg Prod.fst h) ⟨k, hk⟩
      have hz : G.MatrixLinearNs332 j ω = G.MatrixLinearNs332 j ω' := congrArg Prod.snd h
      have hl : lam G ω = lam G ω' :=
        Finset.sum_congr rfl fun k hk => by rw [hx k (Finset.mem_range.mp hk)]
      show zmodDef_370 b _ (lam G ω + _ * core_arithmetic_iff_lem_206 b (G.MatrixLinearNs332 j ω)) = zmodDef_370 b _ (lam G ω' + _ * core_arithmetic_iff_lem_206 b (G.MatrixLinearNs332 j ω'))
      rw [hl, hz]) (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _)
  have hS := (Indep.wittSubspaceDef_454 hT h_step_hyp_51326 fun r => Equiv.addRight (zmodDef_370 b (G.M 0) (G.artinGaloisDef_44 * core_arithmetic_iff_lem_206 b r))).1
  have htop : top G j = fun ω => Equiv.addRight (zmodDef_370 b (G.M 0) (G.artinGaloisDef_44 * core_arithmetic_iff_lem_206 b (G.CoreArithmeticNs286 j ω)))
      (zmodDef_370 b (G.M 0) (lam G ω + (G.S : 𝓞 L) * core_arithmetic_iff_lem_206 b (G.MatrixLinearNs332 j ω))) := by
    funext ω
    simp only [top, Equiv.coe_addRight, combinatorics_graph_eq_lem_3650]
    abel
  rw [htop]
  exact hS

end AnalyticZeroFree.Field.CoreArithmeticNs562
