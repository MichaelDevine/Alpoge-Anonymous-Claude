import Proofs.NumberField.NumberFieldPolyFinrank8
import Proofs.NumberField.NumberFieldFinrankDefs2

noncomputable section
namespace aux_sym_5167.AuxNs2369
open Module NumberField

theorem aux_lem_6477 {N : ℕ} (c : Fin N → ℝ) : ∃ b, ∀ i, c i ≤ b :=
  (Set.finite_range c).bddAbove.imp fun _ h i => h ⟨i, rfl⟩

theorem aux_lem_33000 (all : AuxNs416) (cmp : numberFieldDef_6) (split : numberFieldDef_155) : numberFieldDef_171 := by
  classical
  intro γ n hn hyp
  obtain ⟨N, Φ, hΦ⟩ := all γ (n - 1) (by omega)
  choose! i w hw using hΦ
  have deg : ∀ (Ψ : AuxStruct308) (F : Type) [Field F] [NumberField F] (P : Pair F) v,
      Ψ.schemeNumberFieldFinrankDef Ψ.s Ψ.r Ψ.k (n - 1) P v → P.aux_sym_327 = n - 1 := by
    rintro Ψ F _ _ P v ⟨E, _, _, _, σ, -⟩
    exact ((split F P E).1 _ σ).symm
  have main : numberFieldDef_109 γ n (fun F _ _ P => w F P) := fun Ψ => by
    choose c hc using fun j => cmp (Φ j) Ψ γ (n - 1) (by omega)
    choose c' hc' using fun j => cmp Ψ (Φ j) γ (n - 1) (by omega)
    obtain ⟨b, hb⟩ := aux_lem_6477 c
    obtain ⟨b', hb'⟩ := aux_lem_6477 c'
    refine ⟨max b b', fun F _ _ P v gen aux_sym_6589 => ?_⟩
    have e := deg Ψ F P v aux_sym_6589
    have h₁ := hc _ F P _ v gen (hw F P gen e) aux_sym_6589
    have h₂ := hc' _ F P v _ gen aux_sym_6589 (hw F P gen e)
    exact abs_le.2 ⟨by linarith [hb' (i F P gen e), le_max_right b b'],
      by linarith [hb (i F P gen e), le_max_left b b']⟩
  refine ⟨_, main, fun h' => ⟨fun H => ?_, fun ⟨c, hc⟩ Ψ => ?_⟩⟩
  · choose c hc using fun j => H (Φ j)
    obtain ⟨b, hb⟩ := aux_lem_6477 c
    exact ⟨b, fun F _ _ P gen e => (hc _ F P _ gen (hw F P gen e)).trans (hb _)⟩
  · obtain ⟨c', hc'⟩ := main Ψ
    exact ⟨c + c', fun F _ _ P v gen aux_sym_6589 => (abs_sub_le _ _ _).trans
      (add_le_add (hc F P gen (deg Ψ F P v aux_sym_6589)) (hc' F P v gen aux_sym_6589))⟩

theorem aux_lem_28895 {G : ℕ → ℕ} (all : AuxNs416) (aux_sym_6331 : auxDef_12521) (aux_sym_8326 : numberFieldFinrankDef_37 G) :
    numberFieldFinrankDef_43 G := by
  intro γ n hn hyp h H
  obtain ⟨N, Φ, hΦ⟩ := all γ (n - 1) (by omega)
  choose c hc using fun j => H (Φ j)
  choose c' hc' using fun j => aux_sym_6331 γ (n - 1) (by omega) (Φ j).toAuxStruct323 _ _ _ _ _ (Φ j).aux_sym_7363 (Φ j).pos
    (Φ j).presentation
  obtain ⟨b, hb⟩ := aux_lem_6477 c
  obtain ⟨b', hb'⟩ := aux_lem_6477 c'
  refine ⟨b + b', fun s F _ _ deg le P gen e => ?_⟩
  obtain ⟨j, w, hw⟩ := hΦ F P gen e
  have h₁ := (abs_le.1 (hc j F P w gen hw)).2
  have h₂ := hc' j F P w gen hw _ (aux_sym_8326 s F P deg (by omega))
  linarith [hb j, hb' j]

theorem Pair.le_of_number_field_lem_24 {F : Type} [Field F] [NumberField F] (P : Pair F) : 0 ≤ P.aux_decl_261 := by
  refine div_nonneg (add_nonneg (finsum_nonneg fun l => finsum_nonneg fun _ => Real.log_natCast_nonneg _) ?_)
    (Nat.cast_nonneg _)
  rw [Real.log_abs]
  exact Real.log_intCast_nonneg _

theorem aux_lem_26181 {G : ℕ → ℕ} (H : numberFieldFinrankDef_43 G) : numberFieldFinrankDef_9 := by
  intro γ n r hn _ hyp ε hε h hh
  obtain ⟨c, hc⟩ := H γ n hn hyp h hh
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  refine ⟨G (t + r + γ + n) + c, fun F _ _ deg P gen e => ?_⟩
  have h₁ := hc (t + r + γ + n) F (by omega) (by omega) P gen e
  have h₂ : 1 / (((t + r + γ + n : ℕ) : ℝ) + 1) ≤ 1 / ((t : ℝ) + 1) := by
    gcongr
    omega
  nlinarith [P.le_of_number_field_lem_24]

theorem aux_lem_27569 (cmp : numberFieldDef_6) (split : numberFieldDef_155) : auxDef_7545 := by
  rintro γ n hn hyp h ⟨Φ, ν, ν', s, r, k, c, aux_sym_7363, -, pos, aux_sym_1070, all⟩ Ψ
  obtain ⟨c₁, h₁⟩ := cmp ⟨Φ, ν, ν', s, r, k, aux_sym_7363, pos, aux_sym_1070⟩ Ψ γ (n - 1) (by omega)
  obtain ⟨c₂, h₂⟩ := cmp Ψ ⟨Φ, ν, ν', s, r, k, aux_sym_7363, pos, aux_sym_1070⟩ γ (n - 1) (by omega)
  refine ⟨c + max c₁ c₂, fun F _ _ P v gen aux_sym_6589 => ?_⟩
  have e : P.aux_sym_327 = n - 1 := by
    obtain ⟨E, _, _, _, σ, -⟩ := aux_sym_6589
    exact ((split F P E).1 _ σ).symm
  obtain ⟨w, hw, aux_sym_3679⟩ := all F P gen e
  have := abs_le.1 aux_sym_3679
  exact abs_le.2 ⟨by linarith [h₂ F P v w gen aux_sym_6589 hw, le_max_right c₁ c₂],
    by linarith [h₁ F P w v gen hw aux_sym_6589, le_max_left c₁ c₂]⟩

end aux_sym_5167.AuxNs2369
