import Proofs.Matrix.MatrixFinrankRingHom
import Proofs.Matrix.MatrixDetRingHom34
import Proofs.Matrix.MatrixRingHomSubgroup5
set_option autoImplicit false
noncomputable section

namespace aux_sym_6671.aux_sym_6966.Q
open Matrix aux_sym_6671.Z.AuxNs34
open aux_sym_7836 (aux_sym_10647 Eqv AuxNs34)
open W (aux_sym_816)
open aux_sym_6671.aux_sym_2902 (aux_lem_30736 aux_lem_4726 aux_sym_9260 aux_lem_21845 aux_lem_1067)
variable {D : AuxStruct54} {n p E N q : ℕ} {g : aux_sym_5046 D.n ℚ} {A S : aux_sym_5046 n ℚ}

theorem aux_lem_12688 (h : D.Hom D g) (d : g.det ≠ 0) : D.AuxNs199 D g := aux_lem_32542 d.isUnit h.1 h.2
theorem aux_iff_lem_142 : aux_sym_10647 q A ↔ 0 < q ∧ A.det ≠ 0 ∧ q • A ∈ aux_sym_10380 n ∧ q • A⁻¹ ∈ aux_sym_10380 n := by
  simp only [aux_sym_10647, Nat.cast_smul_eq_nsmul]
  exact and_congr_right' (and_congr_right' ⟨fun ⟨a, b, x, y⟩ => ⟨⟨a, x⟩, b, y⟩, fun ⟨⟨a, x⟩, b, y⟩ => ⟨a, b, x, y⟩⟩)
theorem aux_iff_lem_1045 : Eqv p N A 1 ↔ ∃ j : ℕ, ∃ S ∈ aux_sym_10380 n, p ^ j • (A - 1) = N • S := by
  simp only [Eqv, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  exact exists_congr fun _ => ⟨fun ⟨a, x⟩ => ⟨_, ⟨a, rfl⟩, x⟩, fun ⟨_, ⟨a, e⟩, x⟩ => ⟨a, x.trans (congrArg _ e.symm)⟩⟩
theorem aux_lem_15139 (h : g ∈ aux_sym_995 D p E N) : D.AuxNs199 D g := aux_lem_12688 h.1 h.2.1.choose_spec.2.2.1
theorem aux_sym_9587 (γ : aux_sym_5527 n) : aux_sym_5088 γ ∈ aux_sym_10380 n := ⟨γ.1, rfl⟩
theorem aux_eq_lem_11171 (γ : aux_sym_5527 n) : aux_sym_5088 γ * aux_sym_5088 γ⁻¹ = 1 := (map_mul (aux_sym_7081 n) _ _).symm.trans ((congrArg _ γ.mul_inv).trans (map_one _))
theorem aux_sym_1175 (a : A ∈ aux_sym_10380 n) (s : S ∈ aux_sym_10380 n) (c : N.Coprime q) (e : q • A = N • S) : ∃ T ∈ aux_sym_10380 n, A = N • T := by
  obtain ⟨x, y, h⟩ := Nat.isCoprime_iff_coprime.2 c
  refine ⟨_, add_mem (zsmul_mem a x) (zsmul_mem s y), ?_⟩
  rw [smul_add, smul_comm N y, ← e, ← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, mul_comm _ x, h, one_smul]
theorem aux_lem_9173 {γ δ : aux_sym_5527 D.n} {M : ℕ} (a : γ ∈ D.aux_sym_5807 M) (b : δ ∈ D.aux_sym_5807 M) (c : γ * δ ∈ D.aux_sym_5807 N) (h : g ∈ aux_sym_995 D p E N) :
    aux_sym_5088 γ * g * aux_sym_5088 δ ∈ aux_sym_995 D p E N := by
  have i := aux_lem_28435 (aux_lem_28435 (aux_lem_10051 a) (aux_lem_15139 h)) (aux_lem_10051 b)
  obtain ⟨-, ⟨j, l, d⟩, e⟩ := h
  obtain ⟨q0, -, d1, d2⟩ := aux_iff_lem_142.1 d
  obtain ⟨m, S, s, e⟩ := aux_iff_lem_1045.1 e
  obtain ⟨T, t, c⟩ := aux_lem_29948 (aux_sym_8451 c)
  replace c : aux_sym_5088 γ * aux_sym_5088 δ = 1 + N • T := (map_mul (aux_sym_7081 _) _ _).symm.trans c
  refine ⟨i.2.2, ⟨j, l, aux_iff_lem_142.2 ⟨q0, (det_lem_54 i).ne_zero, ?_, ?_⟩⟩, aux_iff_lem_1045.2 ⟨m, _, add_mem
    (mul_mem (mul_mem (aux_sym_9587 γ) s) (aux_sym_9587 δ)) (nsmul_mem t (p ^ m)), ?_⟩⟩
  · rw [← smul_mul_assoc, ← mul_smul_comm]
    exact mul_mem (mul_mem (aux_sym_9587 γ) d1) (aux_sym_9587 δ)
  · rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_right_inv (aux_eq_lem_11171 γ), inv_eq_right_inv (aux_eq_lem_11171 δ), ← mul_smul_comm,
      ← smul_mul_assoc]
    exact mul_mem (aux_sym_9587 _) (mul_mem d2 (aux_sym_9587 _))
  · rw [smul_add, ← smul_mul_assoc, ← mul_smul_comm, ← e, mul_smul_comm, smul_mul_assoc, smul_comm N, ← smul_add, mul_sub,
      sub_mul, mul_one, c]
    congr 1
    abel

theorem aux_sym_205 : auxDef_6581 := by
  intro D p E N pp c
  classical
  refine ⟨fun g h γ a => ⟨aux_lem_9173 a (inv_mem a) (by rw [mul_inv_cancel]; exact one_mem _) h, fun b => ?_⟩, ?_⟩
  · have := aux_lem_9173 b (one_mem _) (by rwa [mul_one]) h
    rwa [show aux_sym_5088 (1 : aux_sym_5527 D.n) = 1 from map_one (aux_sym_7081 _), mul_one] at this
  rcases eq_or_ne E 0 with rfl | aux_sym_5432
  · exact ⟨∅, Nat.zero_le _, by simp, fun g ⟨_, ⟨j, l, _⟩, _⟩ => ((pow_pos pp.pos j).not_ge l).elim⟩
  obtain ⟨j, l, d⟩ : ∃ j, p ^ j ≤ E ∧ ∀ g ∈ aux_sym_995 D p E N, p ^ j • g ∈ aux_sym_10380 _ ∧ ∃ B, aux_sym_7081 _ B = p ^ j • g⁻¹ :=
    ⟨Nat.log p E, Nat.pow_log_le_self p aux_sym_5432, fun g ⟨_, ⟨j, l, d⟩, _⟩ => by
      obtain ⟨i, e⟩ := Nat.exists_eq_add_of_le' (Nat.le_log_of_pow_le pp.one_lt l)
      rw [e, pow_add, mul_smul, mul_smul]
      exact ⟨nsmul_mem (aux_iff_lem_142.1 d).2.2.1 _, nsmul_mem (aux_iff_lem_142.1 d).2.2.2 _⟩⟩
  choose! d B hB using d
  have q0 := pow_pos pp.pos j
  haveI : NeZero (p ^ j * p ^ j) := ⟨by positivity⟩
  let κ := fun g => (B g).map (Int.castRingHom (ZMod (p ^ j * p ^ j)))
  refine ⟨(Finset.univ.filter fun b => ∃ g ∈ aux_sym_995 D p E N, κ g = b).image (Function.invFunOn κ (aux_sym_995 D p E N)),
    Finset.card_image_le.trans ((Finset.card_le_univ _).trans ?_), fun g h => ?_, fun g h => ?_⟩
  · rw [show Fintype.card (aux_sym_5046 D.n (ZMod (p ^ j * p ^ j))) = ((p ^ j * p ^ j) ^ D.n) ^ D.n by
      simp [Matrix, ZMod.card], ← pow_mul, ← sq, ← sq, ← pow_mul (p ^ j)]
    exact Nat.pow_le_pow_left l _
  · obtain ⟨b, m, rfl⟩ := Finset.mem_image.1 h
    exact Function.invFunOn_mem (Finset.mem_filter.1 m).2
  obtain ⟨h₀, e⟩ := Function.invFunOn_pos (f := κ) ⟨g, h, rfl⟩
  refine Exists.imp (fun γ a => ⟨a.1, _, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, g, h, rfl⟩), a.2⟩)
    (?_ : ∃ γ ∈ D.aux_sym_5807 N, g = aux_sym_5088 γ * Function.invFunOn κ (aux_sym_995 D p E N) (κ g))
  generalize Function.invFunOn κ (aux_sym_995 D p E N) (κ g) = g₀ at h₀ e
  obtain ⟨W, w, e⟩ := aux_lem_22820.1 (aux_lem_1067.2 e)
  rw [hB g h, hB g₀ h₀, mul_smul, ← smul_add] at e
  have u := det_lem_54 (aux_lem_15139 h₀)
  obtain ⟨m, S, s, e1⟩ := aux_iff_lem_1045.1 h.2.2
  obtain ⟨m₀, S₀, s₀, e2⟩ := aux_iff_lem_1045.1 h₀.2.2
  obtain ⟨T, t, aux_sym_7858⟩ := aux_sym_1175 (A := g * g₀⁻¹ - 1) (q := p ^ m * p ^ m₀ * p ^ j) (by
      rw [aux_eq_lem_12967 q0 e, mul_add, mul_nonsing_inv _ (det_lem_54 (aux_lem_15139 h)), add_sub_cancel_left, mul_smul_comm, ← smul_mul_assoc]
      exact mul_mem (d g h) w) (mul_mem (sub_mem (nsmul_mem s (p ^ m₀)) (nsmul_mem s₀ (p ^ m))) ⟨_, hB g₀ h₀⟩)
    (by rw [← pow_add, ← pow_add]; exact c.pow_right _) (by
      rw [← smul_mul_assoc, smul_sub N, smul_comm N, smul_comm N, ← e1, ← e2, smul_comm (p ^ m₀), ← smul_sub, ← smul_sub,
        smul_smul, smul_mul_smul_comm, sub_sub_sub_cancel_right, sub_mul, mul_nonsing_inv _ u])
  obtain ⟨γ, a, b⟩ := aux_lem_24660 (aux_lem_28435 (aux_lem_15139 h) (aux_lem_29732 (aux_lem_15139 h₀))) t (eq_add_of_sub_eq' aux_sym_7858)
  exact ⟨γ, a, by rw [b, nonsing_inv_mul_cancel_right _ _ u]⟩

theorem aux_sym_5659 {R : Type} [Ring R] {a b u u' s t : R} (h : a = b * u + s) (h' : u * u' = 1 + t) : b = a * u' - s * u' - b * t := by
  rw [h, add_mul, mul_assoc, h']; noncomm_ring

theorem aux_sym_8472 (pc : aux_sym_2902.aux_sym_5976) (hk : aux_sym_2902.aux_sym_7685) : auxDef_5913 := by
  intro D C σ y u p E N _ ⟨aux_sym_3759, aux_sym_5246, _⟩ mk α h
  obtain ⟨u', wf, mk', fl⟩ := (aux_sym_2902.aux_lem_419 D (aux_sym_2902.auxDef_13783 C) σ y y u mk).1
  obtain ⟨x, v, m, c⟩ := ((C.lin N _ _ _ _ aux_sym_3759 aux_sym_5246 mk').choose_spec.2 _ (h.1.2 y (C.wf _ _ _ _ mk).1)).1
  obtain ⟨β, i, ⟨d, A, B, d0, hA, hB, aux_sym_3262⟩, rfl, -⟩ := hk D D _ _ _ α y y x u' v (pc D D C C) (aux_lem_15139 h) mk' m
  refine ⟨β, ?_, (fl N aux_sym_3759 _ _).2 ⟨v, m, c⟩⟩
  obtain ⟨v', -, aux_sym_1850⟩ := C.inv _ _ _ _ m
  obtain ⟨e, B', -, e0, hB', -⟩ := aux_sym_2902.aux_lt_lem_165 β⁻¹ 0
  have M0 : 0 < d * (N * e) := by positivity
  have aux_sym_3308 : N ∣ d * (N * e) := (dvd_mul_right N e).mul_left d
  obtain ⟨S, s, aux_sym_5336⟩ := aux_lem_22820.1 (aux_sym_3262 _ M0)
  obtain ⟨T, t, aux_sym_5555⟩ := aux_lem_29948 (wf.inv _ M0).1
  obtain ⟨T', t', aux_sym_3657⟩ := aux_lem_29948 (aux_lem_21845 (aux_sym_1850 _ M0))
  obtain ⟨W, w, aux_sym_9236⟩ := aux_lem_22820.1 (aux_lem_30736 (aux_lem_4726 ((C.wf _ _ _ _ m).2.2.2.1 N _ M0 aux_sym_3308)) (aux_lem_30736 c (wf.aux_sym_6375 N _ M0 aux_sym_3308).2))
  rw [Nat.cast_smul_eq_nsmul] at hA hB hB'
  rw [map_mul, map_mul, show aux_sym_7081 _ A = _ from hA, show aux_sym_7081 _ B = _ from hB, mul_smul_comm, smul_mul_assoc, mul_smul,
    ← smul_add] at aux_sym_5336
  replace aux_sym_5336 := aux_eq_lem_12967 d0 aux_sym_5336
  rw [map_mul] at aux_sym_5555 aux_sym_3657
  have z := fun A : aux_sym_5046 D.n ℤ => (aux_sym_7081 D.n).mem_range_self A
  have aux_sym_8407 : d • β ∈ aux_sym_10380 _ := ⟨B, hB⟩
  have aux_sym_6691 : e • β⁻¹ ∈ aux_sym_10380 _ := ⟨B', hB'⟩
  have aux_sym_7014 := z (u (d * (N * e)))
  have aux_sym_619 := z (u' (d * (N * e)))
  have aux_sym_2634 := z (v (d * (N * e)))
  have aux_sym_6603 := z (v' (d * (N * e)))
  generalize aux_sym_7081 _ (u _) = U at aux_sym_5555 aux_sym_7014
  generalize aux_sym_7081 _ (u' _) = U' at aux_sym_5336 aux_sym_5555 aux_sym_9236 aux_sym_619
  generalize aux_sym_7081 _ (v _) = V at aux_sym_5336 aux_sym_3657 aux_sym_9236 aux_sym_2634
  generalize aux_sym_7081 _ (v' _) = V' at aux_sym_3657 aux_sym_6603
  obtain ⟨R, r, f1⟩ : ∃ R ∈ aux_sym_10380 D.n, β = V * α * U - N • R := ⟨_, nsmul_mem (add_mem (mul_mem s aux_sym_7014) (mul_mem aux_sym_8407 t)) e,
    (aux_sym_5659 aux_sym_5336 aux_sym_5555).trans (by simp only [smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, sub_sub, mul_comm d, mul_assoc N])⟩
  have aux_sym_692 := det_lem_54 (aux_lem_15139 h)
  obtain ⟨-, ⟨j, l, aux_sym_9054⟩, ev⟩ := h
  obtain ⟨q0, -, d1, d2⟩ := aux_iff_lem_142.1 aux_sym_9054
  obtain ⟨m, Y, hY, ev⟩ := aux_iff_lem_1045.1 ev
  refine ⟨i.2.2, ⟨j, l, aux_iff_lem_142.2 ⟨q0, (det_lem_54 i).ne_zero, ?_, ?_⟩⟩, aux_iff_lem_1045.2 ⟨m, _, add_mem (mul_mem (mul_mem aux_sym_2634 hY) aux_sym_7014)
    (nsmul_mem (sub_mem (add_mem (nsmul_mem t (d * e)) (mul_mem w aux_sym_7014)) r) (p ^ m)), ?_⟩⟩
  · rw [f1, smul_sub, ← smul_mul_assoc, ← mul_smul_comm]
    exact sub_mem (mul_mem (mul_mem aux_sym_2634 d1) aux_sym_7014) (nsmul_mem (nsmul_mem r _) _)
  · have f2 : (U' + N • (e • β⁻¹ * S)) * α⁻¹ = β⁻¹ * V + 0 := by
      rw [add_zero, ← mul_nonsing_inv_cancel_right _ (β⁻¹ * V) aux_sym_692, mul_assoc β⁻¹, aux_sym_5336, mul_add,
        nonsing_inv_mul_cancel_left _ _ (det_lem_54 i), mul_smul_comm, mul_smul, smul_mul_assoc]
    have aux_sym_2616 : β⁻¹ * (d * (N * e)) • T' = (d * N) • (e • β⁻¹ * T') := by
      rw [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]
    have aux_sym_9157 := aux_sym_5659 f2 aux_sym_3657
    rw [aux_sym_2616, zero_mul, sub_zero] at aux_sym_9157
    generalize e • β⁻¹ = Z at aux_sym_9157 aux_sym_6691
    rw [aux_sym_9157, smul_sub, ← smul_mul_assoc, ← mul_smul_comm]
    exact sub_mem (mul_mem (mul_mem (add_mem aux_sym_619 (nsmul_mem (mul_mem aux_sym_6691 s) _)) d2) aux_sym_6603) (nsmul_mem (nsmul_mem (mul_mem aux_sym_6691 t') _) _)
  · rw [smul_add N, ← smul_mul_assoc, ← mul_smul_comm, ← ev, mul_smul_comm, smul_mul_assoc, smul_comm N, ← smul_add, f1, mul_sub,
      sub_mul, mul_one, smul_sub N, smul_add N, smul_smul, mul_left_comm N, ← smul_mul_assoc, ← sub_eq_of_eq_add' aux_sym_9236,
      ← sub_eq_of_eq_add' aux_sym_5555, sub_mul]
    congr 1
    abel

end aux_sym_6671.aux_sym_6966.Q
