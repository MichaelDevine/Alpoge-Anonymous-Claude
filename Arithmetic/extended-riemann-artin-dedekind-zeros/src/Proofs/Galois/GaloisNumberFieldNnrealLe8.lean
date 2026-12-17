module

public import Proofs.Measure.MeasureGaloisNumberFieldDefs11
public import Proofs.Galois.GaloisNumberFieldNnrealEq3
public import Proofs.Galois.GaloisNumberFieldDistEq7
public import Proofs.Finset.NnrealFinset20
public import Proofs.Measure.MeasureTendstoNhdsEqZero2
public import Proofs.Measure.MeasureIntegrableGaloisEq

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs2966
open aux_sym_4249 aux_sym_10020 AuxNs355 aux_sym_1256 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : AuxStruct6 L} {c : FinsetStruct h.toExt} {p : aux_sym_360 L}
  (S : AuxNs2966 h c p)

theorem le_of_nnreal_lem_47 {𝒢 : Set (h.W.M.F × h.W.M.F)} {A : ℝ≥0} {ρ γ : ℝ} (hS : Indep S 𝒢 A ρ γ)
    (h𝒢 : ∀ (g : aux_sym_4202 aux_sym_247) (y u : h.W.M.F), (y, u) ∈ 𝒢 → (g • y, g • u) ∈ 𝒢) {y u z : h.W.M.F}
    (h_step_241 : (y, u) ∈ 𝒢) (h_step_18367 : AuxNs3846 y) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {T : aux_sym_1797 → Γ} {T' : aux_sym_1797 → Δ}
    (hT : AuxNs2909 (aux_sym_352 T T')) (h_step_4636 : aux_sym_34 T y) (h_step_15173 : aux_sym_34 T' z) (hz : z.aux_sym_181 = 0) (v : S.R.F) (aux_sym_6589 : aux_sym_34 T' v)
    (N : ℕ) (hN : 1 ≤ N) (hγ : 0 ≤ γ) (h_step_4520 : 2 * N * (aux_sym_2804 y + aux_sym_2804 z) ≤ ρ)
    (h_step_9160 : aux_sym_7723 h.toExt (ρ / (2 * N)) (γ / (4 * N * ρ)) y) (h_step_10338 : aux_sym_7723 h.toExt (ρ / (2 * N)) (γ / (4 * N * ρ)) z) :
    aux_sym_6129 (S.aux_sym_27 (y ⊞₂ z)) v ≤ aux_sym_6129 (S.aux_sym_27 z) v + aux_sym_2804 v * (aux_sym_2804 y / √N + 4 * N * √(N * γ)) := by
  obtain ⟨g, I, I', hd, hI, hI'⟩ := AuxNs6234.aux_lem_24768 (AuxNs1266.aux_lem_29603 hT)
  have hy' : AuxNs6681 I (g • y) := (h_step_4636.smul g).aux_sym_7447 hI
  have hz' : AuxNs6681 I' (g • z) := (h_step_15173.smul g).aux_sym_7447 hI'
  have hv' : AuxNs6681 I' (g • v) := (aux_sym_6589.smul g).aux_sym_7447 hI'
  have h_step_4125 : ∀ {r o : ℝ} {x : h.W.M.F}, aux_sym_7723 h.toExt r o x → aux_sym_7723 h.toExt r o (g • x) := by
    rintro r o x ⟨x₀, h1, h2⟩
    refine ⟨g • x₀, ?_, ?_⟩
    · rw [AuxStruct53.aux_eq_lem_22 h.W]; exact MeasureIntegrableNs25.aux_lem_24246 h.toExt g h1
    · rw [_root_.dist_smul]; exact h2
  have h_step_51707 : (g • z).aux_sym_181 = 0 := by rw [AuxStruct53.aux_eq_lem_22 h.W, AuxStruct53.aux_eq_lem_14757]; exact hz
  have h_step_48919 : aux_sym_2804 (g • v) = aux_sym_2804 v := by
    unfold aux_sym_2804
    conv_lhs => rw [← aux_sym_9332 (X := S.R.F) g]
    exact _root_.dist_smul g v 0
  have key := GaloisNumberFieldNs95.aux_le_lem_2714 S hS h𝒢 (h𝒢 g y u h_step_241) (h_step_18367.g g) hd hy' hz' (g • v) hv' h_step_51707 N hN hγ
    (by rw [GaloisNumberFieldNs12.aux_lem_32242, GaloisNumberFieldNs12.aux_lem_32242]; exact h_step_4520) (h_step_4125 h_step_9160) (h_step_4125 h_step_10338)
  rw [← aux_sym_5795, aux_lem_5077 S, aux_lem_5077 S, aux_sym_5245, aux_sym_5245, h_step_48919, GaloisNumberFieldNs12.aux_lem_32242] at key
  exact key

end aux_sym_10207.AuxNs2966
