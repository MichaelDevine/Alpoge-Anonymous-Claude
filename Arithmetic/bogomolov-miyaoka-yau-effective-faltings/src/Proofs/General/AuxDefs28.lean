import Proofs.General.Log8

namespace aux_sym_5167.aux_sym_7962.AuxNs2938
open aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934

structure AuxNs210 (G : ℕ → ℕ) : Prop where
  good : aux_sym_8606 G
  pole : AuxNs5957.intermediateFieldValuationMvpolyDef
  dual : AuxNs5957.intermediateFieldDerivationDef_9
  ext : AuxNs5957.intermediateFieldDerivationDef_13
  aux_sym_10751 : AuxNs416.AuxNs4368.auxDef_9426
  fld_847 : AuxNs5920
  fld_657 : derivationDef_108
  fld_2448 : AuxNs5256
  fld_1733 : AuxNs5175
  conductor : AuxNs88
  lift : AuxNs5184
  etale : AuxNs6622
  count : AuxNs6103.numberFieldFinrankAevalDef_3
  aux_sym_8186 : AuxNs5983 G^[99 ^ 0] AuxNs32.AuxNs263
  aux_sym_9085 : AuxNs5983 G^[99 ^ 0] auxDef_3752
  aux_sym_5419 : AuxNs5983 G^[99 ^ 0] AuxNs32.AuxNs990
  generator : AuxNs5983 G^[99 ^ 0] AuxNs321
  aux_sym_4025 : AuxNs5983 G^[99 ^ 0] AuxNs1824
  aux_sym_940 : AuxNs5983 G^[99 ^ 0] AuxNs99
  aux_sym_4310 : AuxNs5983 (aux_sym_1727 G)^[99 ^ 0] AuxNs228.auxDef_4300
  model : AuxNs5983 (aux_sym_1727 G)^[99 ^ 0] AuxNs2660.subalgebraCardDef

structure AuxNs5867 : Prop where
  fld_1548 : auxDef_3307
  fld_1763 : auxDef_12010
  fld_1853 : auxDef_13951
  power : auxDef_11152
  fld_675 : auxDef_14069
  denominator : AuxNs5838
  aux_sym_1962 : auxDef_9000
  fld_1282 : auxDef_7576
  fld_655 : auxDef_6087
  fld_714 : auxDef_3373
  cut : auxDef_8370
  fld_2062 : auxDef_9724
  round : AuxNs6029
  fld_2671 : auxDef_1387
  step : AuxNs6565
  shrink : auxDef_11999
  fld_967 : auxDef_4132
  fld_308 : auxDef_5263
  aux_sym_7831 : AuxNs4548
  aux_sym_9968 : auxDef_5648
  points : auxDef_10659
  aux_sym_9188 : auxDef_5656

structure AuxNs1675 : Prop where
  size : auxDef_11104
  aux_sym_9007 : complexNormFinsetDef_6
  aux_sym_4519 : mvpolyPolyCoeffDef_18
  divisors : auxDef_3772
  integers : auxDef_8114
  complex : auxDef_6586
  aux_sym_7373 : auxDef_1425
  monic : auxDef_13137
  aux_sym_3359 : auxDef_1297
  aux_sym_1574 : auxDef_7829
  aux_sym_3758 : auxDef_6883
  canonical : auxDef_14253
  powers : auxDef_11489

variable {G : ℕ → ℕ}

theorem aux_lem_5154 (t : AuxNs210 G) (p : AuxNs5867) (aux_sym_4531 : intermediateFieldDerivationAlgHomDef) :
    AuxNs5983 (aux_sym_1727 (aux_sym_1727 (aux_sym_1727 (aux_sym_1727 G))))^[99 ^ 1] auxDef_10424 := by
  have h₀ := t.good
  have h₁ := h₀.aux_sym_1727
  have h₂ := h₁.aux_sym_1727
  have h₃ := h₂.aux_sym_1727
  have h₄ := h₃.aux_sym_1727
  have pl := p.fld_1548 t.fld_847 t.fld_657 t.fld_2448
  have ul := h₀.aux_lem_28837 0 fun _ h => p.fld_675 t.conductor _ _ h (t.aux_sym_8186.at h₀ 0) (t.generator.at h₀ 0)
  have aux_sym_6886 := h₀.aux_lem_28837 0 fun _ h => p.aux_sym_1962 t.pole _ _ h (t.aux_sym_8186.at h₀ 0) (t.generator.at h₀ 0)
  have fs := h₀.aux_lem_28837 1 fun _ h =>
    p.fld_1282 pl _ _ h (t.aux_sym_8186.at h₀ 1) (p.denominator t.pole pl _ (ul.at h₀ 1)) (aux_sym_6886.at h₀ 1)
  have aux_sym_1945 := h₀.aux_lem_28837 0 fun _ h => p.cut _ _ h (t.aux_sym_8186.at h₀ 0)
  have aux_sym_8154 := h₀.aux_lem_28837 0 fun _ h => p.round t.fld_2448 (p.fld_1763 t.fld_1733) _ _ h (t.aux_sym_8186.at h₀ 0)
    (t.aux_sym_4025.at h₀ 0) (t.aux_sym_940.at h₀ 0)
  have l₁ := t.aux_sym_8186.next h₀
  have sf := h₁.aux_lem_28837 0 fun _ h => p.fld_655 t.dual t.ext t.aux_sym_10751 _ _ h (l₁.at h₁ 0)
    ((t.aux_sym_9085.next h₀).at h₁ 0) (t.aux_sym_4310.at h₁ 0) (t.model.at h₁ 0)
  have lw := h₁.aux_lem_28837 1 fun _ h => p.fld_2062 _ _ h (l₁.at h₁ 1) ((t.aux_sym_9085.next h₀).at h₁ 1) (sf.at h₁ 1)
    (p.fld_714 t.pole _ ((t.aux_sym_5419.next h₀).at h₁ 1))
  have rw := h₁.aux_lem_2203 fun _ h => p.fld_2671 _ _ h ((aux_sym_8154.next h₀).at h₁ 0)
  have l₂ := l₁.next h₁
  have st := h₂.aux_lem_28837 0 fun _ h => p.step _ _ h (l₂.at h₂ 0) (((aux_sym_1945.next h₀).next h₁).at h₂ 0)
    ((lw.next h₁).at h₂ 0) (rw.at h₂ 0)
  have sh := h₃.aux_lem_2203 fun _ h => p.shrink _ _ h ((st.next h₂).at h₃ 0)
  exact h₄.aux_lem_28837 0 fun _ h => p.fld_967 aux_sym_4531 (p.power (p.fld_1853 t.fld_657 t.dual t.ext)) _ _ h
    (((l₂.next h₂).next h₃).at h₄ 0) (((((fs.next h₀).next h₁).next h₂).next h₃).at h₄ 0) (sh.at h₄ 0)

theorem aux_lem_20197 (t : AuxNs210 G) (p : AuxNs5867) (aux_sym_10018 : aux_sym_279.numberFieldPlaceAlgHomDef_4) {G₀ H : ℕ → ℕ} (h₀ : aux_sym_8606 H)
    (h_step_44909 : ∀ b, G₀ b ≤ H b) (le : ∀ b, G b ≤ H b) (small : AuxNs5983 H^[99 ^ 1] auxDef_10424) :
    (aux_sym_6159.auxDef_9033 G₀ → AuxNs5983 (aux_sym_1727 (aux_sym_1727 H))^[99 ^ 1] (AuxNs239 numberFieldFinrankLogDef_86)) ∧
      (logDef_5 G₀ → AuxNs5983 (aux_sym_1727 (aux_sym_1727 H))^[99 ^ 1] (AuxNs239 fun d _ => numberFieldFinrankLogDef_55 d)) := by
  have h₁ := h₀.aux_sym_1727
  have aux_sym_8186 : AuxNs5983 H^[99 ^ 0] AuxNs32.AuxNs263 := fun _ h => t.aux_sym_8186 _ fun b => (le b).trans (h b)
  have aux_sym_4870 := p.fld_308 t.count aux_sym_10018 G₀ _ _ (fun b => (h_step_44909 b).trans (h₀.aux_sym_10940 (Nat.zero_le 1) b))
    (h₀.aux_sym_1034 1 (h₀.aux_sym_1554 (by norm_num))) (aux_sym_8186.at h₀ 1) (small.at h₀ 1)
  have de := p.aux_sym_7831 t.lift t.etale t.dual t.ext _ h₁ ((aux_sym_8186.next h₀).at h₁ 0)
  exact ⟨fun v => h₁.aux_sym_1727.aux_lem_28837 0 fun _ h => p.points aux_sym_10018 p.aux_sym_9968 _ _ _ h₁ h de (aux_sym_4870.1 v),
    fun v => h₁.aux_sym_1727.aux_lem_28837 0 fun _ h => p.aux_sym_9188 aux_sym_10018 p.aux_sym_9968 _ _ _ h₁ h de (aux_sym_4870.2 v)⟩

theorem aux_lem_31798 (s : AuxNs1675) (aux_sym_2126 : AuxNs6255.numberFieldDef_198) (lower : AuxNs6255.numberFieldPolyFinrankDef_13) (h₀ : aux_sym_8606 G)
    (aux_sym_6979 : AuxNs5983 G^[99 ^ 1] (AuxNs239 numberFieldFinrankLogDef_86)) : AuxNs5983 (aux_sym_1727 G) (AuxNs239 auxDef_9775) := by
  have up : ∀ {P Q} (i : ℕ), auxDef_1369 P Q → AuxNs5983 G^[99 ^ i] (AuxNs239 P) → AuxNs5983 G^[99 ^ (i + 1)] (AuxNs239 Q) :=
    fun i y f => h₀.aux_lem_28837 i fun _ h => y _ _ h (f.at h₀ i le_rfl)
  have aux_sym_9439 := up 1 s.divisors aux_sym_6979
  have aux_sym_3558 := up 3 s.aux_sym_7373 (up 2 s.complex aux_sym_9439)
  have aux_sym_7125 := up 4 (s.aux_sym_1574 s.size s.aux_sym_9007) aux_sym_3558
  have aux_sym_5344 := up 5 (s.aux_sym_3758 s.size s.aux_sym_4519) aux_sym_7125
  intro G' h g d hd
  exact ⟨aux_sym_6979.next h₀ (by norm_num) G' h g d hd, aux_sym_9439.next h₀ (by norm_num) G' h g d hd,
    (up 1 s.integers aux_sym_6979).next h₀ (by norm_num) G' h g d hd, aux_sym_3558.next h₀ (by norm_num) G' h g d hd,
    (up 4 s.monic aux_sym_3558).next h₀ (by norm_num) G' h g d hd, (up 4 (s.aux_sym_3359 s.size) aux_sym_3558).next h₀ (by norm_num) G' h g d hd,
    (up 2 (s.canonical aux_sym_2126 lower) aux_sym_9439).next h₀ (by norm_num) G' h g d hd, fun h₃ =>
      ⟨aux_sym_7125.next h₀ (by norm_num) G' h g d hd h₃, aux_sym_5344.next h₀ (by norm_num) G' h g d hd h₃,
        (up 6 s.powers aux_sym_5344).next h₀ (by norm_num) G' h g d hd h₃⟩⟩

end aux_sym_5167.aux_sym_7962.AuxNs2938
