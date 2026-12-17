module
public import Proofs.NumberField.NumberFieldFinsetSum2
import Proofs.Measure.MeasureFinsetCard2

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs1072
open aux_sym_4249 aux_sym_4249.aux_sym_1256

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : AuxNs6046 b c)


namespace AuxNs440

theorem aux_eq_lem_3915 (q : ℕ) (x y : 𝓞 L) : zmodDef_268 b q (x - y) = zmodDef_268 b q x - zmodDef_268 b q y := by
  simpa [aux_eq_lem_477 b] using (auxDef_1389 b q).map_sub x y

theorem aux_iff_lem_1930 (q : ℕ) (x y : 𝓞 L) :
    zmodDef_268 b q x = zmodDef_268 b q y ↔ x - y ∈ Ideal.span {((q : ℕ) : 𝓞 L)} := by
  rw [← aux_iff_lem_1756 b, aux_eq_lem_3915, sub_eq_zero]

theorem ideal_mem_lem_24 (q : ℕ) [NeZero q] (r : aux_sym_8728 D q) (ρ : 𝓞 L) :
    aux_sym_1850 b r + ρ - aux_sym_1850 b (r + zmodDef_268 b q ρ) ∈ Ideal.span {((q : ℕ) : 𝓞 L)} := by
  rw [← aux_iff_lem_1756 b, aux_eq_lem_3915, aux_eq_lem_9790 b, aux_eq_lem_2846 b, aux_eq_lem_2846 b, sub_self]

def aux_decl_32 (b : Module.Basis D ℤ (𝓞 L)) (q : ℕ) [NeZero q] (ρ : 𝓞 L) (r : aux_sym_8728 D q) : 𝓞 L :=
  (Ideal.mem_span_singleton'.1 (ideal_mem_lem_24 (b := b) q r ρ)).choose

theorem aux_eq_lem_15217 (q : ℕ) [NeZero q] (ρ : 𝓞 L) (r : aux_sym_8728 D q) :
    aux_decl_32 b q ρ r * (q : 𝓞 L) = aux_sym_1850 b r + ρ - aux_sym_1850 b (r + zmodDef_268 b q ρ) :=
  (Ideal.mem_span_singleton'.1 (ideal_mem_lem_24 (b := b) q r ρ)).choose_spec

def auxDef_10360 (ρ ζ : 𝓞 L) : aux_sym_8728 D G.aux_sym_447 × aux_sym_8728 D G.B₀ ≃ aux_sym_8728 D G.aux_sym_447 × aux_sym_8728 D G.B₀ :=
  Equiv.prodShear (Equiv.addRight (zmodDef_268 b G.aux_sym_447 ρ))
    fun r => Equiv.addRight (zmodDef_268 b G.B₀ (ζ + (G.R' : 𝓞 L) * G.aux_sym_246 * aux_decl_32 b G.aux_sym_447 ρ r))

theorem aux_lem_14201 (ρ ζ l : 𝓞 L) (p : aux_sym_8728 D G.aux_sym_447 × aux_sym_8728 D G.B₀) :
    zmodDef_268 b (G.M 0) (l + G.aux_sym_246 * aux_sym_1850 b (auxDef_10360 G ρ ζ p).1 + (G.S : 𝓞 L) * aux_sym_1850 b (auxDef_10360 G ρ ζ p).2) =
      zmodDef_268 b (G.M 0) (l + G.aux_sym_246 * aux_sym_1850 b p.1 + (G.S : 𝓞 L) * aux_sym_1850 b p.2) +
        zmodDef_268 b (G.M 0) (ρ * G.aux_sym_246 + ζ * (G.S : 𝓞 L)) := by
  obtain ⟨r, z⟩ := p
  simp only [auxDef_10360, Equiv.prodShear_apply, Equiv.coe_addRight]
  set κ := aux_decl_32 b G.aux_sym_447 ρ r
  set w := ζ + (G.R' : 𝓞 L) * G.aux_sym_246 * κ
  have h1 := aux_eq_lem_15217 (b := b) G.aux_sym_447 ρ r
  have h2 : aux_sym_1850 b (z + zmodDef_268 b G.B₀ w) - (aux_sym_1850 b z + w) ∈ Ideal.span {((G.B₀ : ℕ) : 𝓞 L)} := by
    rw [← aux_iff_lem_1930 (b := b), aux_eq_lem_2846 b, aux_eq_lem_9790 b _ (aux_sym_1850 b z) w, aux_eq_lem_2846 b]
  obtain ⟨μ, hμ⟩ := Ideal.mem_span_singleton'.1 h2
  have hQ : ((G.aux_sym_447 : ℕ) : 𝓞 L) = (G.S : 𝓞 L) * (G.R' : 𝓞 L) := by
    simp only [AuxNs6046.aux_sym_447, AuxNs6046.S]; push_cast; ring
  have hM : ((G.M 0 : ℕ) : 𝓞 L) = (G.S : 𝓞 L) * (G.B₀ : 𝓞 L) := by
    simp only [AuxNs6046.M, AuxNs6046.S, Nat.sub_zero]; push_cast; ring
  rw [hQ] at h1
  rw [← aux_eq_lem_9790 b, aux_iff_lem_1930 (b := b), Ideal.mem_span_singleton']
  refine ⟨μ, ?_⟩
  rw [hM]
  linear_combination (G.S : 𝓞 L) * hμ - G.aux_sym_246 * h1

end AuxNs440

open AuxNs440 in
theorem mem_of_ideal_lem_48 {t : Fin G.N → 𝓞 L} (ht : ∀ j, t j ∈ Ideal.span {G.aux_sym_246, (G.S : 𝓞 L)})
    (S' : Set (Fin G.N → aux_sym_8728 D (G.M 0))) :
    aux_sym_297 (fun ω => (fun j : Fin G.N => top G j ω) ∈ S') =
      aux_sym_297 (fun ω => (fun j : Fin G.N => top G j ω + zmodDef_268 b (G.M 0) (t j)) ∈ S') := by
  classical
  choose ρ ζ h_step_2585 using fun j => Ideal.mem_span_pair.1 (ht j)
  let Y := fun ω => ((fun k : Fin G.n => G.X k ω), G.Z ω, G.R ω,
    fun j : Fin G.N => (G.aux_sym_491 j ω, G.aux_sym_1100 j ω))
  let Φ := (Equiv.refl ((k : Fin G.n) → aux_sym_8728 D (G.aux_sym_10933 k))).prodCongr
    ((Equiv.refl (aux_sym_8728 D G.B₀)).prodCongr ((Equiv.refl (aux_sym_8728 D G.aux_sym_447)).prodCongr
      (Equiv.piCongrRight fun j : Fin G.N => auxDef_10360 G (ρ j) (ζ j))))
  let F : ((k : Fin G.n) → aux_sym_8728 D (G.aux_sym_10933 k)) × aux_sym_8728 D G.B₀ × aux_sym_8728 D G.aux_sym_447 ×
      (Fin G.N → aux_sym_8728 D G.aux_sym_447 × aux_sym_8728 D G.B₀) → Fin G.N → aux_sym_8728 D (G.M 0) := fun y j =>
    zmodDef_268 b (G.M 0) ((∑ k : Fin G.n, (G.s : 𝓞 L) ^ (k : ℕ) * aux_sym_1850 b (y.1 k)) +
      G.aux_sym_246 * aux_sym_1850 b (y.2.2.2 j).1 + (G.S : 𝓞 L) * aux_sym_1850 b (y.2.2.2 j).2)
  have hF : ∀ ω, (fun j : Fin G.N => top G j ω) = F (Y ω) := by
    intro ω; funext j
    simp only [top, lam, F, Y, Finset.sum_range]
  have h_step_35088 : ∀ y, F (Φ y) = fun j => F y j + zmodDef_268 b (G.M 0) (t j) := by
    intro y; funext j
    rw [← h_step_2585 j]
    exact aux_lem_14201 G _ _ _ _
  have hU : AuxNs2909 Y := G.aux_sym_4795
  have hU' : AuxNs2909 fun ω => Φ (Y ω) := aux_sym_1069.aux_lem_17925 hU Φ
  have e1 := AuxNs325.aux_eq_lem_7618 hU (fun y => F y ∈ S')
  have e2 := AuxNs325.aux_eq_lem_7618 hU' (fun y => F y ∈ S')
  have l1 : aux_sym_297 (fun ω => (fun j : Fin G.N => top G j ω) ∈ S') = aux_sym_297 (fun ω => F (Y ω) ∈ S') := by
    congr 1; funext ω; rw [hF]
  have aux_sym_1247 : aux_sym_297 (fun ω => (fun j : Fin G.N => top G j ω + zmodDef_268 b (G.M 0) (t j)) ∈ S') =
      aux_sym_297 (fun ω => F (Φ (Y ω)) ∈ S') := by
    have hF' : ∀ ω (j : Fin G.N), top G j ω = F (Y ω) j := fun ω j => congrFun (hF ω) j
    congr 1; funext ω; rw [h_step_35088]; simp only [hF']
  exact l1.trans (e1.trans (e2.symm.trans aux_sym_1247.symm))

end aux_sym_9833.Field.AuxNs1072
