module

public import Proofs.Measure.MeasureGaloisNumberFieldEq30
public import Proofs.Measure.MeasureGaloisNumberFieldIff3
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasureZmodFilterLe30

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs205.MeasureGaloisNs196
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem card_le_lem_378 (w : AuxNs1686 L) {κ : Type} [Fintype κ] [DecidableEq κ] {q q' N : ℕ} [NeZero q] [NeZero q']
    [NeZero (N * (q / N))] (h_step_48168 : N ≤ q) (X : aux_sym_1797 → aux_sym_8728 w.D q') (h_step_54834 : κ → aux_sym_1797 → aux_sym_8728 w.D q)
    (hU : AuxNs2909 (aux_sym_352 X fun o k => h_step_54834 k o)) :
    ∃ h_step_49720 : κ → aux_sym_1797 → aux_sym_8728 w.D (N * (q / N)), AuxNs2909 (aux_sym_352 X fun o k => h_step_49720 k o) ∧
      aux_sym_297 (fun o => ∃ k j, ((h_step_49720 k o j).val : ℕ) ≠ (h_step_54834 k o j).val) ≤
        Fintype.card κ * Fintype.card w.D * (N : ℝ) / q := by
  classical
  have aux_sym_6804 : N ≠ 0 := fun h => NeZero.ne (N * (q / N)) (by simp [h])
  have aux_sym_1386 : N * (q / N) ≤ q := Nat.mul_div_le q N
  obtain ⟨Θ, hΘ, aux_sym_8036, f, hf⟩ := AuxNs205.card_le_lem_170 (D := κ × w.D) aux_sym_1386
  let Y : aux_sym_1797 → aux_sym_8728 (κ × w.D) q := fun o p => h_step_54834 p.1 o p.2
  let aux_sym_8455 : aux_sym_1797 → aux_sym_8728 w.D q' × aux_sym_8728 (κ × w.D) q := fun o => (X o, Y o)
  have h_step_1054 : AuxNs2909 aux_sym_8455 :=
    aux_sym_1069.aux_lem_17925 hU (Equiv.prodCongr (Equiv.refl _) (Equiv.curry κ w.D (ZMod q)).symm)
  obtain ⟨W, hW, h_step_34015⟩ := AuxNs205.aux_exists_lem_103 (σ := Unit) (fun _ => aux_sym_8455) (fun _ => h_step_1054.1) Θ
  have hE : AuxNs2909 (fun o (_ : Unit) => aux_sym_8455 o) :=
    aux_sym_1069.aux_lem_17925 h_step_1054 (Equiv.funUnique Unit (aux_sym_8728 w.D q' × aux_sym_8728 (κ × w.D) q)).symm
  have h_step_31911 := aux_sym_4249.aux_sym_1256.AuxNs1721.aux_lem_10183 hE hW h_step_34015
  let e2 : (Unit → aux_sym_8728 w.D q' × aux_sym_8728 (κ × w.D) q) × Θ ≃ (aux_sym_8728 (κ × w.D) q × Θ) × aux_sym_8728 w.D q' :=
    { toFun := fun a => (((a.1 ()).2, a.2), (a.1 ()).1)
      invFun := fun b => (fun _ => (b.2, b.1.1), b.1.2)
      left_inv := fun a => Prod.ext (funext fun u => by cases u; rfl) rfl
      right_inv := fun b => rfl }
  have hYW : AuxNs2909 (aux_sym_352 (aux_sym_352 Y W) X) := aux_sym_1069.aux_lem_17925 h_step_31911 e2
  obtain ⟨hu, hpr⟩ := hf Y W X hYW
  refine ⟨fun k o j => f (Y o) (W o) (k, j), ?_, ?_⟩
  · exact aux_sym_1069.aux_lem_17925 hu ((Equiv.prodComm _ _).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.curry κ w.D (ZMod (N * (q / N))))))
  · have aux_sym_398 : (fun o => ∃ k j, ((f (Y o) (W o) (k, j)).val : ℕ) ≠ (h_step_54834 k o j).val) =
        (fun o => ∃ p : κ × w.D, (f (Y o) (W o) p).val ≠ (Y o p).val) := by
      funext o
      exact propext ⟨fun ⟨k, j, h⟩ => ⟨(k, j), h⟩, fun ⟨p, h⟩ => ⟨p.1, p.2, h⟩⟩
    rw [aux_sym_398]
    refine hpr.trans ?_
    rw [Fintype.card_prod]
    have h_step_27044 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have aux_sym_3024 : (q : ℝ) - (N : ℝ) * ((q / N : ℕ) : ℝ) ≤ N := by
      have h1 : q % N + N * (q / N) = q := Nat.mod_add_div q N
      have h2 : q % N < N := Nat.mod_lt q (Nat.pos_of_ne_zero aux_sym_6804)
      have h3 : ((q % N : ℕ) : ℝ) + (N : ℝ) * ((q / N : ℕ) : ℝ) = q := by exact_mod_cast h1
      have h4 : ((q % N : ℕ) : ℝ) ≤ N := by exact_mod_cast h2.le
      linarith
    push_cast
    refine div_le_div_of_nonneg_right ?_ h_step_27044.le
    exact mul_le_mul_of_nonneg_left aux_sym_3024 (by positivity)

end aux_sym_10207.AuxNs205.MeasureGaloisNs196
