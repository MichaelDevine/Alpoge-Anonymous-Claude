module
public import Proofs.NumberField.NumberFieldFinsetSum2
public import Proofs.NumberField.NumberFieldZmodFinsetEq
public import Proofs.NumberField.NumberFieldZmodFinset

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs1072
open aux_sym_4249 aux_sym_4249.aux_sym_1256

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : AuxNs6046 b c)

theorem aux_lem_14856 {j : ℕ} (hj : j < G.N) : AuxNs2909 (top G j) := by
  classical
  let aux_sym_4775 : Fin G.N := ⟨j, hj⟩
  have h1 := (aux_sym_3104 (E := fun ω (k : Fin G.n) => G.X k ω)
    (E' := fun ω => (G.Z ω, G.R ω, fun i : Fin G.N => (G.aux_sym_491 i ω, G.aux_sym_1100 i ω)))).mp G.aux_sym_4795
  have h2 := (aux_sym_3104 (E := G.Z)
    (E' := fun ω => (G.R ω, fun i : Fin G.N => (G.aux_sym_491 i ω, G.aux_sym_1100 i ω)))).mp h1.2.1
  have h3 := (aux_sym_3104 (E := G.R) (E' := fun ω (i : Fin G.N) => (G.aux_sym_491 i ω, G.aux_sym_1100 i ω))).mp h2.2.1
  have hW : AuxNs2909 fun ω => (G.aux_sym_491 j ω, G.aux_sym_1100 j ω) :=
    ((aux_iff_lem_1763 (E := fun (i : Fin G.N) ω => (G.aux_sym_491 i ω, G.aux_sym_1100 i ω))).mp h3.2.1).1 aux_sym_4775
  have h_step_16836 : Indep (fun ω (k : Fin G.n) => G.X k ω) (fun ω => (G.aux_sym_491 j ω, G.aux_sym_1100 j ω)) :=
    h1.2.2.mono (aux_sym_1069.aux_lem_22342 _) (fun ω ω' h => congrArg (fun p => p.2.2 aux_sym_4775) h)
  have hP : AuxNs2909 fun ω => ((fun k : Fin G.n => G.X k ω), (G.aux_sym_491 j ω, G.aux_sym_1100 j ω)) :=
    aux_sym_3104.mpr ⟨h1.1, hW, h_step_16836⟩
  have hQ : AuxNs2909 fun ω => (((fun k : Fin G.n => G.X k ω), G.aux_sym_1100 j ω), G.aux_sym_491 j ω) :=
    aux_sym_1069.aux_lem_17925 hP
      ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm)
  obtain ⟨h_step_40125, -, h_step_23585⟩ := aux_sym_3104.mp hQ
  have hXZ : AuxNs2909 fun ω => ((fun k : Fin G.n => G.X k ω), G.Z ω) :=
    aux_sym_3104.mpr ⟨h1.1, h2.1, h1.2.2.mono (aux_sym_1069.aux_lem_22342 _) (fun ω ω' h => congrArg Prod.fst h)⟩
  obtain ⟨g, hg⟩ := conj' hXZ.1 h_step_40125.1 (aux_sym_1069.aux_lem_22646 hXZ h_step_40125)
  have h_step_40088 : ∀ ω, ∀ k < G.n, G.X k (g.1.symm ω) = G.X k ω := fun ω k hk =>
    congrFun (congrArg Prod.fst (congrFun hg ω)) ⟨k, hk⟩
  have h_step_25692 : ∀ ω, G.Z (g.1.symm ω) = G.aux_sym_1100 j ω := fun ω => congrArg Prod.snd (congrFun hg ω)
  have aux_sym_6910 : ∀ ω, lam G (g.1.symm ω) = lam G ω := fun ω =>
    Finset.sum_congr rfl fun k hk => by rw [h_step_40088 ω k (Finset.mem_range.mp hk)]
  have hB := G.aux_lem_26744 (Nat.zero_le _)
  have hB' : (fun ω => zmodDef_268 b (G.M 0) (G.aux_sym_7269 0 ω)) =
      fun ω => zmodDef_268 b (G.M 0) (lam G ω + (G.S : 𝓞 L) * aux_sym_1850 b (G.Z ω)) :=
    funext fun ω => by rw [aux_eq_lem_6853 G ω, aux_eq_lem_2846]
  rw [hB'] at hB
  have hT : AuxNs2909 fun ω => zmodDef_268 b (G.M 0) (lam G ω + (G.S : 𝓞 L) * aux_sym_1850 b (G.aux_sym_1100 j ω)) := by
    have h := hB.aux_decl_574 g
    have he : aux_decl_574 g (fun ω => zmodDef_268 b (G.M 0) (lam G ω + (G.S : 𝓞 L) * aux_sym_1850 b (G.Z ω))) =
        fun ω => zmodDef_268 b (G.M 0) (lam G ω + (G.S : 𝓞 L) * aux_sym_1850 b (G.aux_sym_1100 j ω)) := by
      funext ω
      show zmodDef_268 b (G.M 0) (lam G (g.1.symm ω) + (G.S : 𝓞 L) * aux_sym_1850 b (G.Z (g.1.symm ω))) = _
      rw [aux_sym_6910, h_step_25692]
    rwa [he] at h
  have h_step_45446 : Indep (fun ω => zmodDef_268 b (G.M 0) (lam G ω + (G.S : 𝓞 L) * aux_sym_1850 b (G.aux_sym_1100 j ω))) (G.aux_sym_491 j) :=
    h_step_23585.mono (fun ω ω' h => by
      have hx : ∀ k < G.n, G.X k ω = G.X k ω' := fun k hk => congrFun (congrArg Prod.fst h) ⟨k, hk⟩
      have hz : G.aux_sym_1100 j ω = G.aux_sym_1100 j ω' := congrArg Prod.snd h
      have hl : lam G ω = lam G ω' :=
        Finset.sum_congr rfl fun k hk => by rw [hx k (Finset.mem_range.mp hk)]
      show zmodDef_268 b _ (lam G ω + _ * aux_sym_1850 b (G.aux_sym_1100 j ω)) = zmodDef_268 b _ (lam G ω' + _ * aux_sym_1850 b (G.aux_sym_1100 j ω'))
      rw [hl, hz]) (aux_sym_1069.aux_lem_22342 _)
  have hS := (Indep.aux_sym_4519 hT h_step_45446 fun r => Equiv.addRight (zmodDef_268 b (G.M 0) (G.aux_sym_246 * aux_sym_1850 b r))).1
  have htop : top G j = fun ω => Equiv.addRight (zmodDef_268 b (G.M 0) (G.aux_sym_246 * aux_sym_1850 b (G.aux_sym_491 j ω)))
      (zmodDef_268 b (G.M 0) (lam G ω + (G.S : 𝓞 L) * aux_sym_1850 b (G.aux_sym_1100 j ω))) := by
    funext ω
    simp only [top, Equiv.coe_addRight, aux_eq_lem_9790]
    abel
  rw [htop]
  exact hS

end aux_sym_9833.Field.AuxNs1072
