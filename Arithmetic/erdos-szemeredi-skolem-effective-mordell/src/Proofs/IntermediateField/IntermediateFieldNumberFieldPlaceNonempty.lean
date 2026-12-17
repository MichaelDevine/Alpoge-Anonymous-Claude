module
public import Proofs.NumberField.NumberFieldPoly5
public import Proofs.Finset.FinsetCardCoeffDefs
public import Proofs.General.ExpCardLe
public import Proofs.Computability.ComputableLe6
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq29
import all Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq29

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module aux_sym_4157 Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open aux_sym_5167.V.aux_sym_7037
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {G : ℕ → ℕ} {hT : AuxStruct81} {s : AuxNs1294} {d b : ℕ} {Ω : Type}

private theorem AuxNs1083.nonempty_of_exp_log_lem (V : AuxNs1083 hT s d Ω) {δ C₀ c₁ c' : ℝ} (hδ : 0 < δ)
    (h_step_15698 : 0 ≤ C₀) (hC₀ : V.aux_sym_10485 ≤ C₀) (h_step_51377 : 0 ≤ c')
    (h_step_35907 : ∀ Q x : ℝ, 0 ≤ Q → 1 ≤ x → Q ≤ Real.exp (2 * V.aux_sym_7170 * x) → s.aux_decl_978 Q ≤ Real.exp (c' * x))
    (h_step_18112 : 0 ≤ c₁)
    (hc₁ : Real.log (s.σ.auxDef_1669 * s.β.d).factorial + (s.σ.auxDef_1669 * s.β.d : ℕ) * (2 * V.aux_sym_7170 + d) ≤ c₁)
    (o : Ω) (pivot : Fin (auxDef_6044 s.σ.g 4))
    (hmax : ∀ a, V.lam o ⟨AuxNs175.aux_decl_324 s.σ.g s.σ.two_le, a⟩ ≤ V.lam o ⟨AuxNs175.aux_decl_324 s.σ.g s.σ.two_le, pivot⟩)
    (h_step_37040 : Real.exp (δ * V.J o) ≤ V.lam o ⟨AuxNs175.aux_decl_324 s.σ.g s.σ.two_le, pivot⟩) :
    Nonempty (AuxNs5542 V pivot ⌈2 * ((4 : ℕ) : ℝ) * C₀ / δ⌉₊ (C₀ + c₁ + c' + 7) δ o) := by
  have aux_sym_5952 : 1 ≤ V.J o := V.aux_sym_95 o
  have h_step_19081 : (V.X o).size ≤ V.J o := V.size_le o
  have hs : 1 ≤ (V.X o).size := (V.X o).aux_le_lem_10575
  have aux_sym_6910 : ∀ i, V.lam o i ≤ Real.exp (C₀ * V.J o) := fun i => by
    rw [← Real.log_le_iff_le_exp (V.aux_sym_9855 o i)]
    have h1 := V.aux_sym_2587 o i
    have h2 := le_abs_self (Real.log (V.lam o i))
    have h3 : V.aux_sym_10485 * V.J o ≤ C₀ * V.J o := mul_le_mul_of_nonneg_right hC₀ (by linarith)
    linarith
  obtain ⟨q, aux_sym_1386, h_step_46304, h_step_44543, h_step_8665, h_step_25250⟩ :=
    hT.fld_2774.1 4 (V.lam o ⟨AuxNs175.aux_decl_324 s.σ.g s.σ.two_le, pivot⟩) δ (V.J o) (by norm_num) hδ (by linarith) h_step_37040
  have h_step_290 := h_step_25250 C₀ h_step_15698
  set A := ⌈2 * ((4 : ℕ) : ℝ) * C₀ / δ⌉₊ with hA
  have aux_sym_2439 : (0 : ℝ) < q := by exact_mod_cast aux_sym_1386
  norm_num at h_step_46304 h_step_44543 h_step_8665
  choose t aux_sym_9449 h_step_21677 htv using fun i => place_log_ne_zero_of_number_field_lem_2 (F := (V.X o).F) (V.aux_sym_9855 o i)
  have h_step_17208 : (0 : ℝ) ≤ V.aux_sym_7170 * ((discr (V.X o).F).natAbs : ℝ) ^ V.aux_sym_7170 := by positivity
  have h_step_6634 := log_le_of_exp_lem_9 h_step_17208 (by positivity) (V.exp_le_lem_168 o)
  obtain ⟨U, h_step_23455, h_step_6681, h_step_14706⟩ := (V.C o).log_le_of_norm_lem (V.admissible o) hT (V.reduced o)
  choose h_step_5662 h_step_53883 using h_step_14706
  have hUc : Real.log U ≤ c₁ * (V.X o).size := by
    have hf : 0 ≤ Real.log (s.σ.auxDef_1669 * s.β.d).factorial := Real.log_natCast_nonneg _
    have hm : (0 : ℝ) ≤ (s.σ.auxDef_1669 * s.β.d : ℕ) := Nat.cast_nonneg _
    refine h_step_6681.trans ?_
    calc Real.log (s.σ.auxDef_1669 * s.β.d).factorial + (s.σ.auxDef_1669 * s.β.d : ℕ) *
          (Real.log (V.aux_sym_7170 * ((discr (V.X o).F).natAbs : ℝ) ^ V.aux_sym_7170) + d * (V.X o).size)
        ≤ Real.log (s.σ.auxDef_1669 * s.β.d).factorial * (V.X o).size + (s.σ.auxDef_1669 * s.β.d : ℕ) *
          ((2 * V.aux_sym_7170 + d) * (V.X o).size) := by
          gcongr
          · nlinarith
          · linarith
      _ ≤ c₁ * (V.X o).size := by nlinarith
  have h_step_54560 : (U : ℝ) ≤ Real.exp (c₁ * (V.X o).size) := by
    rw [← Real.log_le_iff_le_exp (by exact_mod_cast h_step_23455)]
    exact hUc
  have h_step_54918 : ∀ v : InfinitePlace (V.X o).F, ∃ T : aux_sym_6423 s, (V.C o).PlaceStruct (V.f o) T
      (T.aux_sym_226 A (fun i => (t i)⁻¹) (q : (V.X o).F)⁻¹) (U * (q : (V.X o).F) ^ 8) pivot v
      (Real.exp ((C₀ + c₁ + c' + 7) * (V.X o).size)) := fun v => by
    have h_step_508 : ∀ n : ℕ, v ((q : (V.X o).F) ^ n) = (q : ℝ) ^ n := fun n => by
      rw [map_pow, v.map_natCast]
    refine (V.C o).exists_of_place_norm_lem hT (V.reduced o) aux_sym_9449 (fun i => (htv i v).1) (fun i => (htv i v).2)
      (fun i => ?_) (V.aux_sym_9855 o _) ?_
    · rw [inv_pow, map_inv₀, h_step_508, inv_mul_le_iff₀ (pow_pos aux_sym_2439 _), mul_one]
      exact (aux_sym_6910 i).trans h_step_290
    · rw [map_mul, h_step_508, v.map_natCast]
      have hd := h_step_35907 _ _ h_step_17208 hs (V.exp_le_lem_168 o)
      have hp := V.aux_sym_9855 o ⟨AuxNs175.aux_decl_324 s.σ.g s.σ.two_le, pivot⟩
      have hE : Real.exp (c₁ * (V.X o).size) * 256 * Real.exp (c' * (V.X o).size) ≤
          Real.exp ((C₀ + c₁ + c' + 7) * (V.X o).size) := by
        calc Real.exp (c₁ * (V.X o).size) * 256 * Real.exp (c' * (V.X o).size)
            ≤ Real.exp (c₁ * (V.X o).size) * Real.exp (6 * (V.X o).size) * Real.exp (c' * (V.X o).size) := by
              gcongr
              exact exp_le_lem_321.trans (Real.exp_le_exp.2 (by linarith))
          _ = Real.exp ((c₁ + 6 + c') * (V.X o).size) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
          _ ≤ Real.exp ((C₀ + c₁ + c' + 7) * (V.X o).size) := Real.exp_le_exp.2 (by nlinarith)
      calc (U : ℝ) * (q : ℝ) ^ 8 * s.aux_decl_978 (V.aux_sym_7170 * ((discr (V.X o).F).natAbs : ℝ) ^ V.aux_sym_7170)
          ≤ (U : ℝ) * (q : ℝ) ^ 8 * Real.exp (c' * (V.X o).size) := by gcongr
        _ ≤ Real.exp (c₁ * (V.X o).size) * (256 * V.lam o ⟨AuxNs175.aux_decl_324 s.σ.g s.σ.two_le, pivot⟩) *
            Real.exp (c' * (V.X o).size) := by gcongr
        _ = Real.exp (c₁ * (V.X o).size) * 256 * Real.exp (c' * (V.X o).size) *
            V.lam o ⟨AuxNs175.aux_decl_324 s.σ.g s.σ.two_le, pivot⟩ := by ring
        _ ≤ _ := by gcongr
  choose of_complex_lem_734 h_step_23489 using h_step_54918
  refine ⟨{
      q := q
      U := U
      t := t
      fld_2796 := h_step_5662
      place_fld_2 := of_complex_lem_734
      q_pos := aux_sym_1386
      fld_698 := h_step_23455
      aux_sym_8935 := aux_sym_9449
      aux_sym_1894 := ?_
      aux_sym_4943 := ?_
      fld_2064 := fun i => ?_
      log_fld_58 := ?_
      aux_sym_5092 := fun v a => ?_
      fld_1287 := fun l => h_step_53883 l _ _ _ _
      fld_1580 := h_step_23489 }⟩
  · have h_step_21241 : (q : ℝ) ^ 8 ≤ Real.exp (6 + C₀ * V.J o) := by
      rw [Real.exp_add]
      calc (q : ℝ) ^ 8 ≤ 256 * V.lam o ⟨AuxNs175.aux_decl_324 s.σ.g s.σ.two_le, pivot⟩ := h_step_44543
        _ ≤ Real.exp 6 * Real.exp (C₀ * V.J o) := mul_le_mul exp_le_lem_321 (aux_sym_6910 _)
            (V.aux_sym_9855 o _).le (Real.exp_pos _).le
    have := Real.log_le_log (pow_pos aux_sym_2439 8) h_step_21241
    rw [Real.log_pow, Real.log_exp] at this
    push_cast at this
    nlinarith
  · nlinarith
  · have h1 := V.aux_sym_2587 o i
    have h3 : V.aux_sym_10485 * V.J o ≤ C₀ * V.J o := mul_le_mul_of_nonneg_right hC₀ (by linarith)
    have := h_step_21677 i
    nlinarith
  · linarith
  · have aux_sym_6589 := (htv ⟨AuxNs175.aux_decl_324 s.σ.g s.σ.two_le, a⟩ v).2
    rw [map_mul, inv_pow, map_inv₀, map_pow, v.map_natCast, ← div_eq_mul_inv, div_le_iff₀ (pow_pos aux_sym_2439 _)]
    linarith [hmax a]

theorem AuxNs1083.AuxNs5898.exp_le_lem_104 (hG : aux_sym_8606 G) (hs : s.AuxNs5898 b) (hd : d ≤ b)
    {V : AuxNs1083 hT s d Ω} (hV : V.AuxNs5898 b) {m : ℕ} (hm : 0 < m) (hmb : m ≤ b) :
    ∃ A c : ℕ, A ≤ aux_sym_1727^[5] G b ∧ c ≤ aux_sym_1727^[5] G b ∧ ∀ o pivot,
      (∀ a, V.lam o ⟨AuxNs175.aux_decl_324 s.σ.g s.σ.two_le, a⟩ ≤ V.lam o ⟨AuxNs175.aux_decl_324 s.σ.g s.σ.two_le, pivot⟩) →
      Real.exp ((m : ℝ)⁻¹ * V.J o) ≤ V.lam o ⟨AuxNs175.aux_decl_324 s.σ.g s.σ.two_le, pivot⟩ →
      Nonempty (AuxNs5542 V pivot A c (m : ℝ)⁻¹ o) := by
  set n := s.σ.auxDef_1669 * s.β.d
  have hs0 : s.AuxNs5898 (G^[0] b) := hs
  have hs1 : s.AuxNs5898 (G^[1] b) := hs.mono (hG.aux_sym_582 1 b)
  have hn : n ≤ G^[4] b := hG.aux_sym_351 (hG.up (hs0.model.aux_le_lem_3215 hG) (by norm_num)) (hG.aux_sym_224 3 hs.branch.degree)
  have hL : 2 * V.aux_sym_7170 ≤ G^[1] b := by
    rw [two_mul]
    exact hG.aux_sym_266 (hG.aux_sym_224 0 hV.aux_sym_7170) (hG.aux_sym_224 0 hV.aux_sym_7170)
  have h_step_13057 : 3 * b ≤ G^[5] b := hG.aux_sym_351 (hG.aux_le_lem_107 (i := 2) (by norm_num)) (hG.aux_sym_224 4 le_rfl)
  have h_step_25997 : n.factorial + n * (3 * b) ≤ G^[7] b :=
    hG.aux_sym_266 (hG.up (hG.aux_le_lem_55 hn) (by norm_num)) (hG.aux_sym_351 (hG.up hn (by norm_num)) h_step_13057)
  have hc₁ : Real.log n.factorial + (n : ℝ) * (2 * V.aux_sym_7170 + d) ≤ ((n.factorial + n * (3 * b) : ℕ) : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (x := (n.factorial : ℝ)) (by exact_mod_cast n.factorial_pos)
    have h2 : (V.aux_sym_7170 : ℝ) ≤ b := by exact_mod_cast hV.aux_sym_7170
    have h3 : (d : ℝ) ≤ b := by exact_mod_cast hd
    have h4 := mul_le_mul_of_nonneg_left (show 2 * (V.aux_sym_7170 : ℝ) + d ≤ 3 * b by linarith) (Nat.cast_nonneg n)
    push_cast
    linarith
  have hA : 2 * ((4 : ℕ) : ℝ) * (b : ℝ) / (m : ℝ)⁻¹ ≤ (G^[5] b : ℕ) := by
    have h_step_21241 : 8 * b * m ≤ G^[5] b :=
      hG.aux_sym_351 (hG.aux_sym_351 (hG.aux_le_lem_107 (i := 1) (by norm_num)) (hG.aux_sym_224 3 le_rfl)) (hG.aux_sym_224 4 hmb)
    rw [div_inv_eq_mul]
    exact_mod_cast (show (2 * ((4 : ℕ) : ℝ) * b * m : ℝ) = ((8 * b * m : ℕ) : ℝ) by push_cast; ring).le.trans
      (Nat.cast_le.2 h_step_21241)
  have hc : b + (n.factorial + n * (3 * b)) + G^[1 + 40] b + 7 ≤ G^[44] b :=
    hG.aux_sym_266 (hG.aux_sym_266 (hG.aux_sym_266 (hG.aux_sym_224 41 le_rfl) (hG.up h_step_25997 (by norm_num))) (hG.up le_rfl (by norm_num)))
      (hG.aux_le_lem_107 (i := 41) (by norm_num))
  have h_step_40805 : ∀ {x : ℕ} {i : ℕ}, i ≤ 10 ^ 9 → x ≤ G^[i] b → x ≤ aux_sym_1727^[5] G b := fun hi hx =>
    hG.aux_le_lem_8421 (k := 1) (hG.aux_le_lem_498 hi hx) (by norm_num)
  refine ⟨⌈2 * ((4 : ℕ) : ℝ) * (b : ℝ) / (m : ℝ)⁻¹⌉₊, b + (n.factorial + n * (3 * b)) + G^[1 + 40] b + 7,
    h_step_40805 (by norm_num) (hG.aux_le_lem_28 hA), h_step_40805 (by norm_num) hc, fun o pivot hmax h_step_37040 => ?_⟩
  have h := V.nonempty_of_exp_log_lem (C₀ := b) (c' := (G^[1 + 40] b : ℕ)) (by positivity) (Nat.cast_nonneg _) hV.aux_sym_10485
    (Nat.cast_nonneg _) (fun Q x hQ hx hQx => hs1.exp_le_lem_67 hG (c := 2 * V.aux_sym_7170) (by exact_mod_cast hL) hQ hx hQx)
    (Nat.cast_nonneg _) hc₁ o pivot hmax h_step_37040
  have hcast : ((b + (n.factorial + n * (3 * b)) + G^[1 + 40] b + 7 : ℕ) : ℝ) =
      (b : ℝ) + ((n.factorial + n * (3 * b) : ℕ) : ℝ) + ((G^[1 + 40] b : ℕ) : ℝ) + 7 := by push_cast; ring
  rw [hcast]
  exact h

end aux_sym_5167.aux_sym_3096
