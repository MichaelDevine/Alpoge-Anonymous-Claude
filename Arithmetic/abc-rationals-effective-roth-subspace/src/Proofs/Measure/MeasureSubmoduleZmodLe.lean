import Proofs.Measure.MeasureMvpolyTrace
import Proofs.Measure.MeasureZmodPrimeDefs11

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.AuxNs6095
open aux_sym_4249
open aux_sym_4249.AuxNs4096 (aux_sym_7815 AuxStruct286)
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_sym_7328 aux_sym_5591 AuxStruct249 aux_sym_10603 aux_sym_325 aux_sym_4076 aux_decl_877 aux_eq_lem_15621)
open aux_sym_4249.AuxNs4096.aux_sym_9450 (aux_sym_384 AuxStruct4 aux_sym_8139 wittDef_21 submoduleDef_45 submoduleDef_41 submoduleComapDef aux_sym_5845 ev aux_sym_6919 aux_iff_lem_1151 aux_iff_lem_549)

section Spaces
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

private theorem aux_le_lem_8847 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ < γ') :
    submoduleDef_45 p dep (aux_sym_7328 p) ω γ ≤ submoduleDef_41 p dep (aux_sym_7328 p) ω γ' :=
  fun _ hQ => aux_iff_lem_1151.2 fun a ha => lt_of_le_of_lt (aux_sym_6919.1 hQ a ha) h

private theorem aux_le_lem_4072 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') :
    submoduleDef_41 p dep (aux_sym_7328 p) ω γ ≤ submoduleDef_41 p dep (aux_sym_7328 p) ω γ' :=
  fun _ hQ => aux_iff_lem_1151.2 fun a ha => lt_of_lt_of_le (aux_iff_lem_1151.1 hQ a ha) h

private theorem aux_le_lem_6449 {y : AuxNs4096.aux_sym_9450.aux_sym_3628 p ι (aux_sym_7328 p)} {ω : ι → ℝ} {θ θ' : ℝ}
    (h : θ' ≤ θ) :
    submoduleComapDef dep (aux_sym_7328 p) y ω θ ≤ submoduleComapDef dep (aux_sym_7328 p) y ω θ' :=
  fun _ hQ => aux_iff_lem_549.2 fun a ha => lt_of_le_of_lt h (aux_iff_lem_549.1 hQ a ha)

private theorem aux_lem_14378 {n : ℕ} (h_step_32633 : ∀ l, dep l ≤ n) (z : ι → ℤ) :
    ev (aux_sym_7328 p) dep (wittDef_21 p (aux_sym_7328 p) fun l => (((z l : ZMod (p ^ n))).val : ℤ)) =
      ev (aux_sym_7328 p) dep (wittDef_21 p (aux_sym_7328 p) z) :=
  AuxNs4096.aux_sym_9450.aux_eq_lem_8218 fun l =>
    AuxNs4096.aux_sym_9450.witt_eq_lem_2 (G.MeasurableZmodNs.zmod_lem_70 (h_step_32633 l) _)

private theorem aux_le_lem_3739 [DecidableEq ι] (N N' : ℝ) :
    ∀ x : aux_sym_7815 (AuxNs4792 ι (ι → ℤ)), submodulePrimeDef_2 p dep N N' x ≤ submoduleDef_41 p dep (aux_sym_7328 p) 1 N'
  | .atom (.t _ _ _) => inf_le_right
  | .atom (.c _ _) => inf_le_right
  | .sup x _ => inf_le_left.trans (aux_le_lem_3739 N N' x)
  | .inf x y => sup_le (aux_le_lem_3739 N N' x) (aux_le_lem_3739 N N' y)
end Spaces

section aux_sym_8238
variable {ι : Type}

private theorem of_finset_list_lem {V V' : Type} (e : ℝ) (g : V → V') (w : V) (ws : List V)
    (T : Finset ι) (c : ℝ) :
    ((auxDef_3354 w ws T c).map (aux_sym_3626 e)).map (G.auxDef_14061 g) =
      auxDef_3354 (g w) (ws.map g) T ((1 - e) * c - e) := by
  induction ws with
  | nil => rfl
  | cons v ws ih =>
    simp only [auxDef_3354, aux_sym_7815.listDef_3, List.map_cons, List.foldr_cons] at ih ⊢
    exact congrArg (aux_sym_7815.sup _) ih

private theorem aux_lem_5138 {V : Type} (e : ℝ) (g : V → ι → ℤ) {k : ℕ} {K : aux_sym_7815 (AuxNs4792 ι V)}
    (hK : K.AuxNs366 (AuxNs4792.AuxNs149 k)) : ((K.map (aux_sym_3626 e)).map (G.auxDef_14061 g)).AuxNs366 AuxNs331 := by
  have h : (K.map (aux_sym_3626 e)).AuxNs366 fun a => AuxNs331 (G.auxDef_14061 g a) :=
    aux_sym_7815.AuxNs366.aux_decl_5 (fun a ha => by
      cases a with
      | t z T θ => exact ha.1
      | c ω γ => exact ha.1) hK
  exact aux_sym_7815.AuxNs366.aux_decl_5 (fun _ ha => ha) h
end aux_sym_8238

section Prime
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ} {ζ : AuxNs1028.AuxNs5297 W n} {κ : ℝ}
  {X : G.AuxStruct196 dep → aux_sym_1256.aux_sym_1797 → ZMod (p ^ n)}

private theorem zmod_eval_lem_5 (d : AuxStruct249 ζ κ (aux_sym_10603 dep) X) (Y : aux_decl_398 p W.M (aux_sym_10603 dep) κ)
    (hY : Y.toAuxStruct92 = d.aux_sym_3431) {s : AuxStruct286} {P : aux_sym_5591} {σ : ℝ} (aux_sym_8036 : Nonempty (G.aux_sym_788 dep))
    (hA : P.A = s.A * σ) (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N) {V : Type} (y : V → ι → ℤ)
    (x : aux_sym_7815 (AuxNs4792 ι V)) :
    G.aux_sym_7206 s ζ X σ y x =
      (x.map (G.auxDef_14061 fun v l => (((y v l : ZMod (p ^ n))).val : ℤ))).eval (aux_sym_2394 Y.toAuxStruct92 P) := by
  unfold G.aux_sym_7206
  rw [aux_sym_7815.eval_eq_lem_132, aux_sym_7815.eval_eq_lem_5, hY]
  congr 1
  funext a
  cases a with
  | t z T θ => exact G.aux_lem_25749.aux_sym_7982 d aux_sym_8036 hA hN hΔ _ T θ
  | c ω γ => exact G.aux_lem_25749.aux_sym_2845 d aux_sym_8036 hA hN hΔ ω γ
end Prime

theorem aux_lem_3298 : auxDef_5078 := by
  intro scale aux_sym_3431 aux_sym_6678 cells upper lower unit aux_sym_1639 bound ι _ _ dep n c E aux_sym_8036 h_step_32633 hc hE
  obtain ⟨aux_sym_8664, aux_sym_4200, h_step_42243, h_step_9688⟩ := bound ι dep n c E (logSqrtDef_11 (c * n))
    (Fintype.card (aux_sym_384 dep)) (logDef_136 c n E) aux_sym_8036 h_step_32633 hc hE rfl rfl rfl
  set b : ℝ := (Fintype.card (aux_sym_384 dep) : ℝ) with hb
  set a : ℝ := (logSqrtDef_11 (c * n) : ℝ) with ha
  set F : ℝ := (logDef_136 c n E : ℝ) with hF
  have h_step_12808 : Nonempty (G.aux_sym_788 dep) := ⟨⟨(aux_sym_8036.some, 0), (h_step_32633 aux_sym_8036.some).1⟩⟩
  have hb1 : 1 ≤ Fintype.card (aux_sym_384 dep) := Fintype.card_pos_iff.2 h_step_12808
  have h_step_27555 : (1 : ℝ) ≤ b := by rw [hb]; exact_mod_cast hb1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (h_step_32633 aux_sym_8036.some).1.trans_le (h_step_32633 aux_sym_8036.some).2
  have aux_sym_4384 : (4 : ℝ) ≤ E := by exact_mod_cast hE
  set e : ℝ := 1 / (E : ℝ) with he
  have he0 : 0 < e := by positivity
  have h_step_51153 : e ≤ 1 / 4 := by rw [he]; exact one_div_le_one_div_of_le (by norm_num) aux_sym_4384
  have h_step_42209 : (E : ℝ) = 1 / e := by rw [he, one_div_one_div]
  have hna : 0 < (n : ℝ) * a := by positivity
  let s : AuxStruct286 := ⟨n * a, e / (2 * b), hna, by positivity⟩
  have hsN : s.N = e / (2 * b) / (n * a) := rfl
  have h_step_52102 : b ≤ b ^ 3 := le_self_pow₀ h_step_27555 (by norm_num)
  have h_step_10522 : 3 ≤ (n : ℝ) * a := by nlinarith only [hn1, aux_sym_8664]
  have aux_sym_2947 : (E : ℝ) ≤ (E : ℝ) ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  have h_step_41927 : 0 ≤ b ^ 3 * ((n : ℝ) * a) * (E : ℝ) := by positivity
  have h_step_28357 : 5 * b ≤ F := by
    have h_step_17156 : (16 : ℝ) ≤ (E : ℝ) ^ 2 := by nlinarith only [aux_sym_4384]
    have h1 := mul_le_mul h_step_10522 h_step_17156 (by norm_num) hna.le
    have hx := mul_le_mul h_step_52102 h1 (by norm_num) (by positivity)
    linarith only [hx, h_step_9688, h_step_27555]
  have aux_sym_2568 : 1 ≤ F := by linarith
  have h_step_22406 : 2 * b * (n * a) ≤ F * e := by
    rw [he, mul_one_div, le_div_iff₀ (by positivity)]
    have h_step_36039 :=
      mul_le_mul_of_nonneg_left (mul_le_mul h_step_52102 aux_sym_2947 (by positivity) (by positivity)) hna.le
    have h0 : 0 ≤ (n : ℝ) * a * (b * E) := by positivity
    linarith only [h_step_36039, h0, h_step_9688]
  refine ⟨s, ?_, ?_, ?_, ?_, ?_⟩
  · change (n : ℝ) * a ≤ F
    linarith only [h_step_22406, mul_nonneg hna.le (by linarith : 0 ≤ 2 * b - 1),
      mul_nonneg (by linarith : (0 : ℝ) ≤ F) (by linarith : 0 ≤ 1 - e)]
  · change e / (2 * b) ≤ 1
    rw [div_le_one (by positivity)]
    linarith
  · change e / (2 * b) / (n * a) ≤ 1
    rw [div_le_one hna, div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul h_step_10522 h_step_27555 zero_le_one hna.le, h_step_51153]
  · change 1 ≤ F * (e / (2 * b) / (n * a))
    rw [← mul_div_assoc, ← mul_div_assoc, div_div, le_div_iff₀ (by positivity)]
    linarith
  intro p _ _ W ζ σ X V y k hk ex aux_sym_4795 hσ hp
  have hσ' : ((k : ℝ) + 1) * F ^ 2 ≤ σ := by rw [hF]; exact_mod_cast hσ
  have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_step_119 : (k : ℝ) * F * F ≤ σ := by linarith only [hσ', sq_nonneg F]
  have h_step_36822 : F ≤ k * F * F := by
    have := mul_le_mul aux_sym_6640 (le_mul_of_one_le_left (by linarith) aux_sym_2568 : F ≤ F * F) (by linarith)
      (by linarith)
    linarith only [this]
  have h_step_51382 : 5 ≤ σ := by linarith only [h_step_36822, h_step_119, h_step_28357, h_step_27555]
  have h_step_41279 : 0 < σ := by linarith
  have h_step_37040 : 320 * b ^ 3 * n * a / e ^ 2 ≤ σ := by
    have aux_sym_5187 : e ^ 2 = 1 / (E : ℝ) ^ 2 := by rw [he, div_pow, one_pow]
    rw [aux_sym_5187, div_div_eq_mul_div, div_one]
    linarith only [h_step_9688, h_step_36822, h_step_119]
  have sizes : AuxNs6858 (Fintype.card (aux_sym_384 dep)) n a e σ :=
    ⟨hb1, (h_step_32633 aux_sym_8036.some).1.trans_le (h_step_32633 aux_sym_8036.some).2, ⟨he0, h_step_51153⟩, ⟨aux_sym_8664, aux_sym_4200⟩, h_step_37040⟩
  set P := aux_sym_161 (Fintype.card (aux_sym_384 dep)) n a e σ with hP
  obtain ⟨h80, -, -, -, -, -, -, h_step_26491⟩ := scale _ n a e σ P sizes rfl
  have h_step_15752 : (125 : ℝ) ≤ p := by
    have h5 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5) h_step_51382 3
    norm_num at h5
    linarith only [h5, hp]
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at h_step_15752
  have h_step_4679 : ∀ l, dep l ≤ n := fun l => (h_step_32633 l).2
  have lt : ∀ β : aux_sym_384 dep, aux_sym_10603 dep β < n := fun β => lt_of_lt_of_le β.2 (h_step_32633 β.1.1).2
  obtain ⟨aux_sym_3452⟩ := ex.blocks (aux_sym_10603 dep) X lt aux_sym_4795
  let d : AuxStruct249 ζ (σ ^ 2) (aux_sym_10603 dep) X := ⟨ex, lt, aux_sym_4795, aux_sym_3452⟩
  obtain ⟨Y, hY⟩ := aux_sym_3431 p W n ζ (σ ^ 2) (aux_sym_384 dep) (aux_sym_10603 dep) X d
  obtain ⟨aux_sym_4323, h_step_19795⟩ := d.eventually_filter_exists_lem_4 hp2
  obtain ⟨D, ⟨wd⟩, hD⟩ :=
    (h_step_19795.and (aux_sym_6678 p (aux_sym_384 dep) (aux_sym_10603 dep) W.M (σ ^ 2) Y.toAuxStruct92 P aux_sym_4323 (1 / (4 * σ))
      (by positivity))).exists
  obtain ⟨M⟩ := hD (by rw [hY]; exact wd)
  obtain ⟨π, aux_sym_2418, hdist, hcell⟩ := cells p ι dep
  have h_step_19833 : 0 ≤ P.R + P.Δ := by
    have hR : P.R = σ ^ 2 := rfl
    rw [hR]
    linarith only [sq_nonneg σ, h80, h_step_27555]
  obtain ⟨Z⟩ := hcell W.M (σ ^ 2) Y.toAuxStruct92 P D (1 / (4 * σ)) h_step_19833 (h_step_26491.trans_le hp) M
  let S : PrimeDistCardStruct p dep n a e σ := ⟨h_step_32633, sizes, hp, W.M, Y, aux_sym_2418, ⟨π, hdist⟩, Z⟩
  have h_step_13420 : P.A = s.A * σ := rfl
  have hPN : P.N = s.N * σ := rfl
  have h_step_22529 : P.Δ = s.ε * P.N := rfl
  have h_step_23566 : 0 < P.N := by rw [hPN]; exact mul_pos s.aux_sym_2120 h_step_41279
  have aux_sym_398 := zmod_eval_lem_5 d Y hY h_step_12808 h_step_13420 hPN h_step_22529 y
  have hF0 : 0 ≤ F := by linarith
  refine ⟨fun _ _ => mul_nonneg hF0 (AuxStruct315.aux_le_lem_9282 _ _), fun _ _ _ => ?_,
    fun _ _ _ => ?_, ?_, ?_⟩
  · rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (AuxStruct315.aux_le_lem_7259 _ _ _) hF0
  · rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (AuxStruct315.aux_le_lem_4895 _ _ _) hF0
  · intro z w ws T T' a' c' hT hTT' hyp
    rw [aux_sym_398, aux_sym_398, of_finset_list_lem]
    have key := upper p ι dep n a e σ S (fun l => (((y z l : ZMod (p ^ n))).val : ℤ))
      (fun l => (((y w l : ZMod (p ^ n))).val : ℤ))
      (ws.map fun v l => (((y v l : ZMod (p ^ n))).val : ℤ))
      T T' ((1 - e) * (c' - a') - e) ((1 - e) * a' - e) hT hTT' (fun Q hQ aux_sym_6589 => ?_)
    · rw [show (1 - e) * (c' - a') - e + ((1 - e) * a' - e) + e = (1 - e) * c' - e by ring] at key
      calc F * AuxStruct315.rel _ _ ≤ F * (5 * b / σ) := mul_le_mul_of_nonneg_left key hF0
        _ ≤ 1 / k := by
          rw [mul_div_assoc', div_le_div_iff₀ h_step_41279 (by positivity)]
          have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_step_28357 hF0)
            (by linarith : (0 : ℝ) ≤ k)
          linarith only [h5, h_step_119]
    · have hQ' : Q ∈ submoduleDef_41 p dep (aux_sym_7328 p) 1 ((1 + 3 * e) * ((1 - e) * (s.N * σ))) := by
        refine aux_le_lem_4072 ?_ hQ
        rw [← hPN]
        linarith only [mul_nonneg (mul_nonneg he0.le h_step_23566.le) (by linarith : 0 ≤ 1 - 3 * e)]
      have h0 := hyp Q hQ' fun v hv' => by
        refine aux_le_lem_6449 (θ := ((1 - e) * (c' - a') - e) * P.N) ?_ ?_
        · rw [← hPN]
          linarith only [mul_nonneg (mul_nonneg he0.le h_step_23566.le) (by linarith : 0 ≤ 1 - 2 * e)]
        · rw [G.aux_lem_25749.aux_sym_968 h_step_4679]
          refine aux_sym_6589 _ ?_
          rcases List.mem_cons.1 hv' with rfl | h
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (List.mem_map_of_mem h)
      rw [← aux_lem_14378 h_step_4679] at h0
      exact h0
  · intro z T a' K Q hT ha' hK hwK hQ hA
    rw [aux_sym_398, aux_sym_398]
    have hx : e ≤ (1 - e) * a' - e := by
      linarith only [mul_nonneg (by linarith : 0 ≤ 1 - e) (by linarith : 0 ≤ a' - 3 * e),
        mul_nonneg he0.le (by linarith : 0 ≤ 1 - 3 * e)]
    have key := lower p ι dep n a e σ S (fun l => (((y z l : ZMod (p ^ n))).val : ℤ)) T
      ((1 - e) * a' - e)
      ((K.map (aux_sym_3626 e)).map (G.auxDef_14061 fun v l => (((y v l : ZMod (p ^ n))).val : ℤ))) hT hx
      (aux_lem_5138 e _ hK) (fun G' hG' => ?_)
    · set K' := (K.map (aux_sym_3626 e)).map (G.auxDef_14061 fun v l => (((y v l : ZMod (p ^ n))).val : ℤ))
        with hK'
      have hw : (aux_decl_877 K' : ℝ) ≤ k := by
        rw [hK', aux_eq_lem_15621, aux_eq_lem_15621]
        exact_mod_cast hwK
      have h_step_1806 : F * ((aux_decl_877 K' + 1) * (5 * b / σ)) ≤ 1 := by
        rw [← mul_div_assoc, mul_div_assoc', div_le_one h_step_41279]
        have h1 : ((aux_decl_877 K' : ℝ) + 1) * (5 * b) ≤ ((k : ℝ) + 1) * F :=
          mul_le_mul (by linarith) h_step_28357 (by positivity) (by positivity)
        linarith only [mul_le_mul_of_nonneg_left h1 hF0, hσ']
      calc (1 : ℝ) ≤ F * expCardProdDef dep n a e - F * ((aux_decl_877 K' + 1) * (5 * b / σ)) := by linarith
        _ = F * (expCardProdDef dep n a e - (aux_decl_877 K' + 1) * (5 * b / σ)) := by ring
        _ ≤ F * AuxStruct315.rel _ _ := mul_le_mul_of_nonneg_left key hF0
    · have hQ' :
          ev (aux_sym_7328 p) dep (wittDef_21 p (aux_sym_7328 p) fun l => (((y z l : ZMod (p ^ n))).val : ℤ)) Q ≠ 0 := by
        rw [aux_lem_14378 h_step_4679]
        exact hQ
      obtain ⟨H, hH, hGH⟩ := unit p ι dep _ Q G' (2 * e * P.N) hQ'
      obtain ⟨h, hmem⟩ := hA H (aux_le_lem_8847 (by
        rw [← hPN]
        linarith only [mul_pos (mul_pos he0 h_step_23566) (show 0 < 1 - 3 * e by linarith)]) hH)
      have hFH := aux_sym_1639 p ι V dep (s.N * σ) e y
        (fun v l => (((y v l : ZMod (p ^ n))).val : ℤ)) K
        (fun v l => (G.MeasurableZmodNs.zmod_lem_70 (h_step_32633 l).2 _).symm) ⟨Q * H, h⟩ hmem
      rw [show G' = Q * H + (G' - Q * H) by ring]
      exact Submodule.add_mem_sup hFH ⟨hGH, Submodule.sub_mem _ hG' (aux_le_lem_3739 _ _ _ hFH)⟩

end aux_sym_5167.AuxNs6095
