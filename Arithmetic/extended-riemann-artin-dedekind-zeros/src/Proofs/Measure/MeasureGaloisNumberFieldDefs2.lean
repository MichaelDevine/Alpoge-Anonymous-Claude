module
public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.Galois.GaloisNumberFieldAlgHomLe27

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs1752
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field aux_sym_10207.AuxNs316

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure AlgHomStruct3 (E : AuxNs3964 L) (m r : ℕ) (F : ℕ → AuxNs3964.AuxNs2220 L) (c : ℕ) where
  aux_sym_5829 : ℕ → (L ≃ₐ[ℚ] L)
  G : AuxNs6046 (E.w.aux_decl_33 1) E.w.aux_sym_9065
  C : AuxNs6553 E.g m G.n aux_sym_5829 (((G.q₀ : ℕ) : ℝ) * (1 - 1 / E.sc.T))
  fld_14 : (G.q₀ : ℕ) = E.P
  n_eq : G.n = r
  aux_sym_8414 : G.N = 2
  aux_sym_10723 : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)
  M_eq : G.M 0 = E.top
  fld_2869 : ∀ i ≤ G.n, C.aux_sym_8338 i = E.aux_sym_205 (F i)
  aux_sym_1605 : AlgHomLogCardStruct E.w G c (AuxStruct286.depth E.sc m) E.g E.p aux_sym_5829
  aux_sym_939 : ∀ i ≤ G.n, AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m (C.aux_sym_8338 i)
  adm : ∀ k < G.n, aux_sym_7570 E.w E.sc m (G.aux_sym_10933 k) ∧ aux_sym_7570 E.w E.sc m (G.M k)
  g : Fin 2 → auxDef_4947
  mv : ∀ j : Fin 2, ∀ k < G.n,
    aux_decl_574 (g j) (G.X k) = E.w.auxDef_6287 1 (G.X k) fun o => G.finsetDef_11 k * E.w.algHomDef_175 1 (G.aux_sym_491 j.1) o
  Ê : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ r)
  H : Fin 2 → aux_sym_1797 → aux_sym_8728 E.w.D (E.auxDef_6353 r)
  aux_sym_4795 : AuxNs2909 fun ω => (Ê ω, H 0 ω, H 1 ω, fun k : {k : Fin G.n // 1 ≤ k.1} => G.X k.1 ω)
  agree : ∀ j : Fin 2, aux_sym_297 (fun ω =>
    E.w.algHomDef_175 1 (aux_decl_574 (g j) fun ω => zmodDef_268 (E.w.aux_decl_33 1) (G.M 0) (G.aux_sym_7269 0 ω)) ω ≠
      E.w.algHomDef_175 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.algHomDef_175 1 (H j) ω) ≤ E.sc.τ / 4

end aux_sym_10207.AuxNs1752

end
