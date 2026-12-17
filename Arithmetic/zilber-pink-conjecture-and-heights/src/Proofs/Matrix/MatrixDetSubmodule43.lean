import Proofs.MvPolynomial.MvpolyComplexLogDefs
import Proofs.Matrix.MatrixDetRingHomEq29
import Proofs.Matrix.MatrixDetComplexEq44
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_7188.H.AuxNs2729
open Matrix W

section
variable {A A' κ κ' : Type} {X : Set A} {Y : Set A'} {π : A' → A}
theorem of_complex_lem_141 [Fintype κ] {B B' : ℝ} {k : ℕ} {a : A → ℂ} {b : A → κ → ℂ} {a' : A' → ℂ} (h : AuxNs188 X B k a b) (l : B ≤ B')
    (m : Set.MapsTo π Y X) (e : ∀ y ∈ Y, a' y = a (π y)) : AuxNs188 Y B' k a' fun y => b (π y) :=
  let ⟨P, p, q, r, s⟩ := h
  ⟨P, p, q, fun y u => e y u ▸ r _ (m u), fun σ x t z => (s σ x t z).trans (by gcongr)⟩
theorem of_complex_lem_166 [Fintype κ] {B B' : ℝ} {k : ℕ} {a a' : A → ℂ} {b : A → κ → ℂ} (h : AuxNs188 X B k a b) (l : B ≤ B')
    (e : ∀ y ∈ X, a' y = a y) : AuxNs188 X B' k a' b := of_complex_lem_141 (π := id) h l (Set.mapsTo_id _) e
theorem of_complex_lem_390 {a : A → κ → ℂ} {b : A → κ' → ℂ} {ν : ℕ} (h : AuxNs1361 X a b ν) (m : Set.MapsTo π Y X) (s : Set.SurjOn π Y X) :
    AuxNs1361 Y (fun y => a (π y)) (fun y => b (π y)) ν := by
  refine ⟨fun k P u v => Submodule.span_mono (fun Q w => ?_) (h.1 k P u fun x z => ?_), fun y u v => h.2 _ (m u) fun x z => ⟨z, ?_⟩⟩
  · exact ⟨w.1, w.2.1, fun y z => w.2.2 _ (m z)⟩
  · obtain ⟨y, u, rfl⟩ := s z
    exact v y u
  · obtain ⟨x, t, rfl⟩ := s z
    rintro _ ⟨k, P, c, d, rfl⟩
    exact (v t).2 _ ⟨k, P, c, d, rfl⟩
end
theorem aux_eq_lem_9037 {m n : ℕ} {α : Matrix (Fin m) (Fin n) ℚ} {α' : Matrix (Fin n) (Fin m) ℚ} (h : α * α' = 1) (y : aux_sym_3583 m ℝ) :
    aux_sym_816 α (aux_sym_816 α' y) = y := by
  rw [aux_sym_816, aux_sym_816, mulVec_mulVec, show α.map Rat.cast * α'.map Rat.cast = (α * α').map Rat.cast from
    (Matrix.map_mul (f := Rat.castHom ℝ)).symm, h, Matrix.map_one _ Rat.cast_zero Rat.cast_one, one_mulVec]
theorem det_exists_lem (jac : auxDef_6107) {D D' : AuxStruct54} {α N β β'} (h : D'.AuxNs199 D α) (d : ∀ i k, (α i k).den ∣ N) (aux_sym_3759 : 0 < N) (b : AuxStruct50 D β) (b' : AuxStruct50 D' β') :
    ∃ J, aux_sym_1065 D D' β β' (aux_sym_816 α) J (N ^ 2 * (aux_sym_9261 D'.L ℤ).det.natAbs) := by
  obtain ⟨s, e, J, aux_sym_7167, aux_sym_4350, aux_sym_725, aux_sym_5151⟩ := jac D D' α N β β' h d aux_sym_3759 b b'
  refine ⟨fun y => (J y).det, ⟨h.2.2.2, s⟩, ⟨aux_sym_7167, aux_sym_4350, fun f u => (aux_sym_725 f u).1⟩, ⟨e, fun s u y m => ?_⟩, fun M k f u => mul_assoc M _ _ ▸ aux_sym_5151 M k f u⟩
  refine .trans ?_ (det_complex_eq_of_matrix_lem_8 e (s (aux_sym_816 α y)) (fun j i => aux_decl_266 D (β i) (s · j) (aux_sym_816 α y)) (J y))
  simp only [aux_decl_357, fun j => (aux_sym_725 _ (u j)).2 y m]

theorem aux_lem_6361 {D D' : AuxStruct54} {β β' π π' J J' L L' r M w Δ} {z' : _ → Fin r → ℂ} (t : aux_sym_1065 D D' β β' π J L) (t' : aux_sym_1065 D' D β' β π' J' L')
    (i : ∀ y, π' (π y) = y) (e' : AuxNs79 D' M w z' Δ) (b : AuxStruct50 D' β') : ∀ y ∈ D'.X, J y * J' (π y) = 1 := fun y u => by
  obtain ⟨I, n⟩ := e'.aux_sym_8220 β' b y u
  obtain ⟨g, aux_sym_3055⟩ := t.wr
  obtain ⟨g', aux_sym_2416⟩ := t'.wr
  have := (aux_sym_3055 _ (fun j => t'.aux_sym_5811.2.2 _ (e'.aux_sym_4243 (I (j.cast (congrArg (· + 1) g')))).1.1) y u).trans (congrArg (J y * ·)
    (aux_sym_2416 (fun x => z' x ∘ I) (fun j => (e'.aux_sym_4243 (I j)).1.1) _ (t.on.1 u)))
  simp only [i] at this
  exact mul_right_cancel₀ n (by rw [one_mul, mul_assoc]; exact this.symm)
theorem aux_lem_26548 {D D' : AuxStruct54} {α N} (i : D'.AuxNs199 D α) (d : ∀ i k, (α i k).den ∣ N) (p : 0 < N ^ 2 * (aux_sym_9261 D'.L ℤ).det.natAbs) :
    ∃ α', D.AuxNs199 D' α' ∧ (∀ i k, (α' i k).den ∣ N ^ 2 * (aux_sym_9261 D'.L ℤ).det.natAbs) ∧ α * α' = 1 ∧ α' * α = 1 := by
  obtain ⟨α', ⟨-, hm⟩, ⟨aux_sym_7635, aux_sym_4725⟩, x, x', _, A', -, u, v⟩ := aux_sym_9152.det_exists_lem_2 i d
  refine ⟨α', ⟨le_antisymm (rank_le_width _) (by simpa [aux_sym_7635] using rank_mul_le_right α α'), i.2.1.symm, hm⟩,
    fun i k => aux_lem_460 (congrFun (congrFun u i) k) p ?_, aux_sym_7635, aux_sym_4725⟩
  rw [v]
  exact dvd_mul_left _ _
theorem aux_lem_10245 {A κ κ' : Type} [Fintype κ] [Fintype κ'] {Y : Set A} {B B₁ B₂ : ℝ} {w w' : ℕ} {d d' l l' ρ : ℂ} {J J' : A → ℂ}
    {a : A → κ → ℂ} {b : A → κ' → ℂ} (h : ∀ j, AuxNs188 Y B₁ w (fun y => d * (l' ^ w / l ^ w' * (J y ^ w * a y j) ^ w')) b)
    (h' : ∀ j, AuxNs188 Y B₂ w' (fun y => d' * (l ^ w' / l' ^ w * (J' y ^ w' * b y j) ^ w)) a) (hd : aux_sym_1830 B₁ d) (hd' : aux_sym_1830 B₂ d')
    (le : B₁ + B₂ ≤ B) (aux_sym_7933 : l ≠ 0) (h_step_44865 : l' ≠ 0) (hρ : ρ ^ w' = l' ^ w / l ^ w') (one : ∀ y ∈ Y, J y * J' y = 1) :
    AuxNs21 Y B (d * d') w' w (fun y => (ρ * J y ^ w) • a y) b := by
  refine ⟨fun j => of_complex_lem_166 (K.of_complex_lem_274 (h j) hd') le fun y _ => ?_,
    fun j => of_complex_lem_166 ((MvpolyPolyNs67.aux_lem_9000 _ _ _ Y _ 0 w' 1 _ a b one_pos (K.of_complex_lem_274 (h' j) hd)).2.2.2.2 fun y => ρ * J y ^ w)
      ((add_comm B₂ B₁).trans_le le) fun y u => ?_⟩
  · simp only [← hρ, Pi.smul_apply, smul_eq_mul]
    ring
  · have := left_ne_zero_of_mul_eq_one (one y u)
    simp only [mul_pow, hρ, eq_inv_of_mul_eq_one_right (one y u), ← pow_mul, mul_comm w w', inv_pow]
    field_simp
theorem aux_lem_24192 {B B₁ B₂ : ℝ} {d d' : ℂ} (hd : aux_sym_1830 B₁ d) (hd' : aux_sym_1830 B₂ d') (le : B₁ + B₂ ≤ B) : aux_sym_1830 B (d * d') := ⟨hd.1.mul hd'.1, fun σ => by
  rw [map_mul, norm_mul]
  exact (mul_le_mul (hd.2 σ) (hd'.2 σ) (norm_nonneg _) (Real.exp_nonneg _)).trans ((Real.exp_add _ _).ge.trans (Real.exp_le_exp.2 le))⟩
theorem aux_lem_805 {Δ N ν k k' : ℕ} (c : ℕ) {B : ℝ} (b : 0 ≤ B) (aux_sym_3759 : 0 < N) (h_step_5294 : 0 < ν) (aux_sym_5270 : 0 < k) (h_step_45392 : 0 < k') (q : k ≤ Δ) (q' : k' ≤ Δ) :
    (Δ + B + Real.log ((N ^ 2 * k' : ℕ) * ν) + 2) ^ c + (Δ + B + Real.log (((N ^ 2 * k') ^ 2 * k : ℕ) * ν) + 2) ^ c ≤
      (Δ + B + Real.log (N * ν) + 2) ^ (3 * c + 1) := by
  have n1 := aux_sym_373 (c := c) b aux_sym_3759 h_step_5294 (mul_pos (pow_pos aux_sym_3759 2) h_step_45392) (Nat.mul_le_mul (Nat.pow_le_pow_right aux_sym_3759 (by norm_num))
    (q'.trans (Nat.le_self_pow three_ne_zero _)))
  have aux_sym_6544 := aux_sym_373 (c := c) (Δ := Δ) b aux_sym_3759 h_step_5294 (mul_pos (pow_pos (mul_pos (pow_pos aux_sym_3759 2) h_step_45392) 2) aux_sym_5270)
    ((Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ q') 2) q).trans_eq (by ring))
  linarith

theorem aux_decl_351 : auxDef_6859 := by
  intro _ jac aux_sym_8482 n
  obtain ⟨c, H⟩ := aux_sym_8482 n
  refine ⟨3 * c + 1, fun D D' r r' M M' w w' z z' Δ β β' lam h_step_53604 B N ν l m m' k k' b aux_sym_3759 h_step_5294 e e' a a' => ?_⟩
  by_cases l' : D'.n ≤ n
  swap
  · refine ⟨1, one_ne_zero, ⟨isIntegral_one, fun σ => ?_⟩, fun α h => (l' (h.2.1.trans_le l)).elim⟩
    rw [map_one, norm_one, ← Nat.cast_mul]
    exact Real.one_le_exp (by have := Real.log_natCast_nonneg (N * ν); positivity)
  have aux_sym_5270 : ∀ D : AuxStruct54, 0 < (aux_sym_9261 D.L ℤ).det.natAbs := fun D =>
    Int.natAbs_pos.2 (Int.cast_ne_zero.1 ((Int.cast_det _).trans_ne (L.det_ne_zero_lem_7 (R := ℚ) D.mem)))
  have aux_sym_1403 : ∀ {D : AuxStruct54} {r M w} {z : _ → Fin r → ℂ} {β lam}, aux_sym_2064 D M w z β lam ((Δ + 2) ^ (3 * c + 1)) B →
      aux_sym_2064 D M w z β lam ((Δ + 2) ^ c) B := fun ⟨a, b, S, s, t⟩ =>
    ⟨a, b, S, ⟨s.1, fun k q => s.2 k (q.trans (Nat.pow_le_pow_right (by omega) (by omega)))⟩, t⟩
  have L1 := mul_pos (pow_pos aux_sym_3759 2) (aux_sym_5270 D')
  have le := aux_lem_805 c b aux_sym_3759 h_step_5294 (aux_sym_5270 D) (aux_sym_5270 D') (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le k))
    (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le k'))
  obtain ⟨d, d0, hd, h⟩ := H D D' r r' M M' w w' z z' Δ β β' lam h_step_53604 B _ ν l l' m m' b L1 h_step_5294 e e' (aux_sym_1403 a) (aux_sym_1403 a')
  obtain ⟨d', h_step_42966, hd', h'⟩ := H D' D r' r M' M w' w z' z Δ β' β h_step_53604 lam B _ ν l' l m' m b (mul_pos (pow_pos L1 2) (aux_sym_5270 D)) h_step_5294 e' e
    (aux_sym_1403 a') (aux_sym_1403 a)
  refine ⟨d * d', mul_ne_zero d0 h_step_42966, aux_lem_24192 hd hd' le, fun α i aux_sym_9054 c1 c2 => ?_⟩
  obtain ⟨α', i', h_step_32349, aux_sym_7635, aux_sym_4725⟩ := aux_lem_26548 i aux_sym_9054 L1
  obtain ⟨J, t⟩ := det_exists_lem jac i aux_sym_9054 aux_sym_3759 a.1 a'.1
  obtain ⟨J', t'⟩ := det_exists_lem jac i' h_step_32349 L1 a'.1 a.1
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (h_step_53604 ^ w / lam ^ w') e'.pos.2.2.2.1
  have aux_sym_10146 := of_complex_lem_390 c2 t'.on.1 t'.on.2
  simp only [aux_eq_lem_9037 aux_sym_7635] at aux_sym_10146
  obtain ⟨φ, f, g⟩ := t.aux_sym_5811.2.1
  exact ⟨fun y => ρ * J y ^ w, ⟨fun x => ρ * φ x ^ w, (f.pow w).const_mul ρ, fun y u => congrArg (ρ * · ^ w) (g y u)⟩,
    aux_lem_10245 (J' := fun y => J' (aux_sym_816 α y)) (h _ J t c1) (fun j => of_complex_lem_141 (h' _ J' t' aux_sym_10146 j) le_rfl t.on.1 fun y _ => by rw [aux_eq_lem_9037 aux_sym_4725])
      hd hd' le a.2.1 a'.2.1 hρ (aux_lem_6361 t t' (aux_eq_lem_9037 aux_sym_4725) e' a'.1)⟩

end aux_sym_6671.aux_sym_7188.H.AuxNs2729
