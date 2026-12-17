import Proofs.NumberField.NumberFieldMvpolyMatrix62
import Proofs.Polynomial.PolyMatrixRingHom

namespace AuxNs4304

open AuxNs2092.K AuxNs2092.K.aux_sym_6445 Matrix SchemeGaloisNs aux_sym_4240.K

theorem ring_hom_complex_iff_lem_9 : ∃ D T : ℕ → ℕ, Computable D ∧ Computable T ∧ ∀ (g N M : ℕ) (W : ℕ → ℕ → aux_sym_4014) (y : ℕ → aux_sym_4014)
    (ζ : aux_sym_4014) (e : aux_sym_4014 →+* ℂ), M ≠ 0 → 8 ∣ N → N ∣ M → e ζ = ex (1 / M ^ 2) →
    (∀ j < M ^ g * M ^ g, y j = W (listSumDef (N * M) g (auxDef_10726 M g j) (auxDef_9068 M g j)) 0) →
    ((∃ (Ω : _) (κ : ℂ), aux_sym_4990 Ω ∧ κ ≠ 0 ∧ ∀ (l : aux_sym_6119 (Fin g) (N * M)) (b : aux_sym_6119 (Fin g) N),
        aux_sym_296 N Ω (aux_decl_185 M (up l)) b = κ * e (W (auxDef_12421 l) (auxDef_12421 b))) ↔
      ((aux_sym_3755 fun b => y (aux_sym_9982 g M b) ≠ 0) ∧ AuxNs2290 ζ (D (g + M)) (T (g + M)) fun b => y (aux_sym_9982 g M b)) ∧
        ∀ L < (N * M) ^ g * (N * M) ^ g, ∀ B < N ^ g * N ^ g, listSumDef_13 g N M ζ W L B) := by
  obtain ⟨D, hD, null⟩ := ring_hom_complex_ne_zero_lem
  obtain ⟨A, hA, -, aux_sym_9358⟩ := aux_sym_2504.complex_computable_ne_zero_lem_2
  refine ⟨D, fun n => A n * (D n + 1), hD, Primrec.nat_mul.to_comp.comp hA (Computable.succ.comp hD),
    fun g N M W y ζ e M₀ h_step_21241 hM z hy => ?_⟩
  have := NeZero.mk M₀
  have : NeZero N := ⟨ne_zero_of_dvd_ne_zero M₀ hM⟩
  have val (Ω) (c : aux_sym_6119 (Fin g) M) : aux_sym_4578 Ω (aux_sym_1701.aux_sym_152 (aux_sym_1701.aux_sym_9366 c)) = aux_sym_1156 M Ω c :=
    congrArg _ (by ext <;> simp [aux_sym_283, aux_sym_1701.aux_sym_152, aux_sym_1701.aux_sym_9366])
  have rule {κ} (aux_sym_6518 : κ ≠ 0) (L B) :
      listSumDef_13 g N M (e ζ) (fun L B => κ * e (W L B)) L B ↔ listSumDef_13 g N M ζ W L B := by
    simp only [listSumDef_13]
    rw [mul_assoc, mul_left_comm _ κ, mul_right_inj' aux_sym_6518, ← map_pow, ← map_pow, ← map_mul, ← map_mul, e.injective.eq_iff]
  refine ⟨fun ⟨Ω, κ, h, aux_sym_6518, w⟩ => ?_, fun ⟨⟨aux_sym_8905, aux_sym_2835⟩, w⟩ => ?_⟩
  · have col (r : aux_sym_6119 (Fin g) M) : aux_sym_1156 M Ω r = κ * e (W (listSumDef (N * M) g (auxDef_10726 M g (auxDef_12421 r))
        (auxDef_9068 M g (auxDef_12421 r))) 0) := by
      have le := Nat.le_mul_of_pos_left M (NeZero.pos N)
      have := w (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le) 0
      beta_reduce at this
      rw [aux_eq_lem_13289 h, aux_sym_79, show aux_sym_283 (0 : aux_sym_6119 (Fin g) N) = 0 by ext <;> simp [aux_sym_283], ← aux_eq_lem_1191 (s := N * M)
        (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le) (aux_eq_lem_12669 r),
        ← aux_eq_lem_1191 (f := 0) (f' := 0) 0 (by simp)] at this
      refine (congrArg (aux_sym_4578 Ω) (aux_sym_10726 r)).trans (.trans (b := aux_sym_4578 Ω (aux_decl_185 M (up (m := N * M)
        (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le)))) rfl ?_)
      simpa [sym, listSumDef, ex] using this
    have v (r : aux_sym_6119 (Fin g) M) : aux_sym_4578 Ω (aux_sym_1701.aux_sym_152 (aux_sym_1701.aux_sym_9366 r)) = κ * e (y (aux_sym_9982 g M r)) := by
      rw [val, hy _ (aux_sym_9982 g M r).2]
      exact col r
    refine ⟨⟨fun b => (aux_sym_2504.ne_zero_of_matrix_complex_lem_17 (h_step_21241.trans hM) M₀ h b).imp fun c o =>
      ⟨o.1, fun q => o.2 (by rw [v, q, map_zero, mul_zero])⟩, fun l le x hx => ?_⟩, fun L hL B hB => ?_⟩
    · have := aux_sym_9358 g M l (.trans (by decide) (h_step_21241.trans hM)) M₀ (fun m => e (x m)) (fun P lt => by
        simpa only [← z, aux_sym_4240.K.row, map_zpow₀, map_sum, map_mul, map_zero] using congrArg e (hx P (Nat.cast_le.2
          (lt.le.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ le)))))) Ω h
      simp only [aux_sym_2504.aux_sym_8261, v, Finset.prod_mul_distrib, mul_left_comm _ (∏ _ : Fin l, κ), ← Finset.mul_sum, ← map_prod,
        ← map_mul, ← map_sum] at this
      exact (map_eq_zero e).1 ((mul_eq_zero.1 this).resolve_left (Finset.prod_ne_zero_iff.2 fun _ _ => aux_sym_6518))
    · obtain ⟨l, hl⟩ := (aux_sym_9982 g (N * M)).surjective ⟨L, hL⟩
      obtain ⟨b, hb⟩ := (aux_sym_9982 g N).surjective ⟨B, hB⟩
      obtain rfl : auxDef_12421 l = L := congrArg Fin.val hl
      obtain rfl : auxDef_12421 b = B := congrArg Fin.val hb
      exact (rule aux_sym_6518 _ _).1 (z ▸ (iff_of_matrix_complex_lem hM h col l b).2 (w l b))
  obtain ⟨κ, Ω, aux_sym_6518, h, v⟩ := null g M aux_sym_4014 e ζ z (h_step_21241.trans hM) M₀ _ aux_sym_8905 fun l le x hx => aux_sym_2835 l le x fun P _ => hx P le_top
  exact ⟨Ω, κ, h, aux_sym_6518, fun l b => (iff_of_matrix_complex_lem (W := fun L B => κ * e (W L B)) hM h (fun r => (val Ω r).symm.trans
    ((v r).trans (congrArg (κ * e ·) (hy _ (aux_sym_9982 g M r).2)))) l b).1 (z ▸ (rule aux_sym_6518 _ _).2 (w _ (aux_sym_9982 g _ l).2 _ (aux_sym_9982 g _ b).2))⟩

theorem AuxNs4983.aux_lem_14200 {ζ : aux_sym_4014} {g N M : ℕ} {w : aux_sym_6119 (Fin g) (N * M) → aux_sym_6119 (Fin g) N → aux_sym_4014}
    (h : AuxNs4983 ζ (M := M) w) (M₀ : M ≠ 0) (h_step_21241 : 8 ∣ N) (hM : N ∣ M) {e : aux_sym_4014 →+* ℂ} (he : e ζ = ex (1 / M ^ 2)) :
    ∃ (Ω : _) (κ : ℂ), aux_sym_4990 Ω ∧ κ ≠ 0 ∧ ∀ l b, aux_sym_296 N Ω (aux_decl_185 M (up l)) b = κ * e (w l b) := by
  obtain ⟨D, T, -, -, key⟩ := ring_hom_complex_iff_lem_9
  obtain ⟨e', Ω, κ, aux_sym_7719, k⟩ := h
  have inj (s : ℕ) : Function.Injective (auxDef_12421 : aux_sym_6119 (Fin g) s → ℕ) :=
    Fin.val_injective.comp (aux_sym_9982 g s).injective
  obtain ⟨W, hW⟩ : ∃ W : ℕ → ℕ → aux_sym_4014, ∀ l b, w l b = W (auxDef_12421 l) (auxDef_12421 b) :=
    ⟨Function.extend auxDef_12421 (fun l => Function.extend auxDef_12421 (w l) 0) 0, fun l b => by
      rw [(inj _).extend_apply, (inj _).extend_apply]⟩
  simp only [hW] at k ⊢
  exact (key g N M W _ ζ e M₀ h_step_21241 hM he fun _ _ => rfl).2 ((key g N M W _ ζ e' M₀ h_step_21241 hM aux_sym_7719 fun _ _ => rfl).1 ⟨Ω, κ, k⟩)

end AuxNs4304
