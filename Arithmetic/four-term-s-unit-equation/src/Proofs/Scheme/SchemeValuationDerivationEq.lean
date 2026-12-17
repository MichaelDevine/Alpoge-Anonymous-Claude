import Proofs.Scheme.SchemeIdealRingHom

noncomputable section
namespace aux_sym_5167.AuxNs1900
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F]
local notation "ι" => algebraMap K F

theorem aux_eq_lem_16378 (q : ℝ) (n m : ℕ) (h : q * n = m) : aux_sym_326 q ^ n = (1 / 2) ^ m := by
  rw [aux_sym_326, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), neg_mul, h, Real.rpow_neg (by norm_num),
    Real.rpow_natCast, one_div, inv_pow]
theorem aux_lt_lem_1122 (q : ℝ) : 0 < aux_sym_326 q := Real.rpow_pos_of_pos two_pos _

section
variable {t : F} [aux_sym_10736 K t]
local notation "A" => aux_sym_3833 K t
local notation "T" => aux_decl_268 K t
def aux_sym_22.AuxNs346 (R : aux_sym_22 K t) (L : List (ℕ × A)) : Prop :=
  R.aux_sym_8606 1 (fun _ => 1) ∧ R.aux_sym_8606 1 R.T ∧ L.Forall fun q => R.aux_sym_8606 q.1 fun x => R.ρ x q.2
def aux_sym_6713 (x z : A) : A := (x ^ 4 + 1 - T ^ 4 - z ^ 4) * (z ^ 4 - 1) + (x ^ 4 - T ^ 4) * T ^ 4 - (z ^ 4 - 1)
variable (K t) in
structure aux_sym_190 where
  (x z x' t' z' p : A)
  hp : p = z * x' - x * z'
  aux_sym_5889 : aux_sym_4202 1 x
  aux_sym_9587 : aux_sym_4202 1 z
  aux_sym_423 : aux_sym_4202 2 x'
  gt' : aux_sym_4202 2 t'
  aux_sym_2925 : aux_sym_4202 2 z'
  gp : aux_sym_4202 2 p
  aux_sym_8704 : aux_sym_4202 2 (T * x' - x * t')
  aux_sym_5159 : aux_sym_4202 2 (z * t' - T * z')
  eq : x ^ 8 + 1 = T ^ 8 + z ^ 8
  aux_sym_3261 : x ^ 7 * x' = T ^ 7 * t' + z ^ 7 * z'
  speed : aux_sym_6 (p - x * z) < 1
  h2 : ‖(2 : K)‖ = 1 / 2
  spec : Spec K t
  red : ∀ L : List (ℕ × A), (L.Forall fun q => aux_sym_4202 q.1 q.2) → ∃ R : aux_sym_22 K t, R.AuxNs346 L
  aux_sym_3054 : ∀ (L : List (ℕ × A)) (μ π s y₀ y₁ : A), (L.Forall fun q => aux_sym_4202 q.1 q.2) → aux_sym_10149 π → aux_sym_6 (2 : A) ≤ aux_sym_6 (μ ^ 4) →
    aux_sym_6 (z - 1) ≤ aux_sym_6 μ → aux_sym_6 (x - T) ≤ aux_sym_6 μ → aux_sym_6 (2 * μ ^ 2) < aux_sym_6 π → aux_sym_4202 3 y₀ → aux_sym_4202 3 y₁ →
    aux_sym_6 (aux_sym_6713 x z * p - π * s - T ^ 7 * y₀ - y₁) < aux_sym_6 π → ∃ R : aux_sym_22 K t, R.AuxNs346 L ∧ ∃ y y', R.aux_sym_8606 3 y ∧ R.aux_sym_8606 3 y' ∧
      ∀ v, R.ρ v s = R.T v ^ 7 * y v + y' v

variable {D : Derivation K F F}
def listDef_90 (L : List (ℕ × A)) : Set (ℕ × F) := {(1, 1), (1, t)} ∪ (fun q : ℕ × A => (q.1, (q.2 : F))) '' {q | q ∈ L}
theorem of_list_lem_67 (L : List (ℕ × A)) : (listDef_90 L).Finite := (Set.toFinite _).union ((List.finite_toSet L).image _)
theorem Frame.aux_sym_10975 {Φ : Frame D t} {L : List (ℕ × A)} (h : Φ.AuxNs1035 (listDef_90 L)) (hL : L.Forall fun q => aux_sym_4202 q.1 q.2) :
    ∃ o, (Φ.aux_sym_27 o).AuxNs346 L := by
  have o : Φ.aux_sym_8606 1 fun _ => 1 := h (1, 1) (Or.inl (Or.inl rfl)) (AuxNs1678.mono AuxNs1678.aux_sym_62 zero_le_one) (aux_lem_12193 aux_eq_lem_11652.le)
  refine ⟨o, (Frame.aux_sym_8606.aux_sym_27 o o).congr fun x => aux_eq_lem_8509.symm,
    Frame.aux_sym_8606.aux_sym_27 o (h (1, t) (Or.inl (Or.inr rfl)) AuxNs1678.aux_decl_268 (aux_lem_12193 aux_le_lem_8088)), ?_⟩
  rw [List.forall_iff_forall_mem] at hL ⊢
  exact fun q hq => Frame.aux_sym_8606.aux_sym_27 o (h _ (Or.inr ⟨q, hq, rfl⟩) (hL q hq) (aux_lem_12193 q.2.2))

namespace aux_sym_190
variable (C : aux_sym_190 K t)
include C
theorem aux_sym_6544 : aux_sym_6 (2 : A) = 1 / 2 := norm_eq_lem_82.trans C.h2
theorem aux_sym_2390 : (2 : A) ≠ 0 := aux_ne_zero_lem_888 (by rw [C.aux_sym_6544]; norm_num)
theorem aux_sym_246 : (C.z ^ 8 - 1) * C.p = T ^ 7 * -(C.z * (T * C.x' - C.x * C.t')) + C.x * C.z' := by
  rw [C.hp]; linear_combination -C.z * C.x' * C.eq + C.z * C.x * C.aux_sym_3261
theorem aux_sym_9138 {y y' : A} (hy : aux_sym_4202 3 y) (hy' : aux_sym_4202 3 y') : max (aux_sym_6 y) (aux_sym_6 y') ≤ aux_sym_6 (T ^ 7 * y + y') := by
  refine le_of_not_gt fun h => ?_
  obtain ⟨c, hc, e⟩ := aux_lem_11678 y y'
  have c0 : c ≠ 0 := aux_ne_zero_lem_888 (((aux_sym_3290 _).trans_lt h).trans_eq e.symm)
  obtain ⟨u, rfl, -, aux_sym_9835⟩ := hc.aux_sym_148 ((le_max_left _ _).trans_eq e.symm)
  obtain ⟨u', rfl, -, h_step_5191⟩ := hc.aux_sym_148 ((le_max_right _ _).trans_eq e.symm)
  obtain ⟨R, -, -, h1, h2⟩ := C.red [(3, u), (3, u')] ⟨aux_sym_9835 _ hy, h_step_5191 _ hy'⟩
  have h3 : aux_sym_6 (T ^ 7 * u + u') < 1 := hc.aux_sym_9148 (((congrArg aux_sym_6 (by ring)).trans_lt h).trans_eq e.symm)
  have h4 : ∀ v, R.ρ v u = 0 ∧ R.ρ v u' = 0 := fun v => by
    have := R.z h3 v
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
    have b : R.ρ v u = 0 := AuxStruct114.aux_sym_256 (j := 3) (y := R.ρ v u') (R.aux_sym_2812 v) (AuxStruct114.aux_sym_1867 7) (h1.1 v) (h2.1 v)
      (by c2 (R.G v).two, this) (by decide)
    exact ⟨b, by simpa [b] using this⟩
  exact (max_lt (hc.aux_sym_117 c0 ((R.ker _).2 fun v => (h4 v).1)) (hc.aux_sym_117 c0 ((R.ker _).2 fun v => (h4 v).2))).ne e.symm
theorem aux_sym_10449 {π s y y' : A} (hπ : aux_sym_10149 π) (hy : aux_sym_4202 3 y) (hy' : aux_sym_4202 3 y') (h : aux_sym_6 (π * s - (T ^ 7 * y + y')) < aux_sym_6 π) :
    ∃ u u', aux_sym_4202 3 u ∧ aux_sym_4202 3 u' ∧ ∀ (R : aux_sym_22 K t) v, R.ρ v s = R.T v ^ 7 * R.ρ v u + R.ρ v u' := by
  have h1 := (C.aux_sym_9138 hy hy').trans ((congrArg aux_sym_6 (by ring)).trans_le (aux_le_lem_8268 (aux_le_lem_6500 π s) h.le))
  obtain ⟨u, rfl, -, aux_sym_9835⟩ := hπ.aux_sym_148 ((le_max_left _ _).trans h1)
  obtain ⟨u', rfl, -, h_step_5191⟩ := hπ.aux_sym_148 ((le_max_right _ _).trans h1)
  refine ⟨u, u', aux_sym_9835 _ hy, h_step_5191 _ hy', fun R v => ?_⟩
  have := R.z (hπ.aux_sym_9148 (g := s - (T ^ 7 * u + u')) ((congrArg aux_sym_6 (by ring)).trans_lt h)) v
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
  exact sub_eq_zero.1 this
theorem aux_sym_2567 {π s y y' : A} (hπ : aux_sym_10149 π) (hy : aux_sym_4202 3 y) (hy' : aux_sym_4202 3 y')
    (h : aux_sym_6 ((C.z ^ 8 - 1) * C.p - π * s - T ^ 7 * y - y') < aux_sym_6 π) :
    ∃ u u', aux_sym_4202 3 u ∧ aux_sym_4202 3 u' ∧ ∀ (R : aux_sym_22 K t) v, R.ρ v s = R.T v ^ 7 * R.ρ v u + R.ρ v u' := by
  refine C.aux_sym_10449 (y := -(C.z * (T * C.x' - C.x * C.t')) - y) (y' := C.x * C.z' - y') hπ
    (((C.aux_sym_9587.mul C.aux_sym_8704).aux_sym_191).aux_sym_60 hy) ((C.aux_sym_5889.mul C.aux_sym_2925).aux_sym_60 hy') ?_
  rw [← aux_eq_lem_9090]; exact (congrArg aux_sym_6 (by rw [C.aux_sym_246]; ring)).trans_lt h
theorem aux_decl_445 {u g : A} (h : ∀ (R : aux_sym_22 K t) v, R.ρ v u ≠ 0) : aux_sym_6 (u * g) = aux_sym_6 g := by
  refine le_antisymm (aux_le_lem_6008 u g) (le_of_not_gt fun a => ?_)
  obtain ⟨c, hc, e⟩ := aux_sym_4817 g
  have c0 : c ≠ 0 := aux_ne_zero_lem_888 (((aux_sym_3290 _).trans_lt a).trans_eq e.symm)
  obtain ⟨r, rfl, -⟩ := hc.aux_sym_148 e.ge
  obtain ⟨R, -⟩ := C.red [] trivial
  have h3 : aux_sym_6 (u * r) < 1 := hc.aux_sym_9148 (((congrArg aux_sym_6 (by ring)).trans_lt a).trans_eq e.symm)
  refine (hc.aux_sym_117 c0 ((R.ker r).2 fun v => ?_)).ne e.symm
  have := R.z h3 v
  rw [map_mul] at this
  exact (mul_eq_zero.1 this).resolve_left (h R v)
end aux_sym_190
end

variable {D : Derivation K F F} {a : Fin 4 → F} {la : K}
theorem AuxStruct10.aux_decl_181 (h : AuxStruct10 D a la) (i : Fin 4) : a i ∈ AuxNs1678 K (a 1) 1 := fun u hu => by
  have := h.aux_sym_8767 u hu 3 1 (by decide)
  rw [h.one, map_one] at this
  rw [pow_one, this]; exact Finset.le_sup (f := fun i => u (a i)) (Finset.mem_univ i)
theorem AuxStruct10.aux_decl_187 (h : AuxStruct10 D a la) (i j : Fin 4) : aux_sym_9366 D a la i j ∈ AuxNs1678 K (a 1) 2 := AuxNs1678.aux_decl_448 (fun u hu => by
  obtain ⟨m, m0, hm⟩ : ∃ m, m ≠ 0 ∧ u m = max 1 (u (a 1)) := by
    rcases le_total (u (a 1)) 1 with b | b
    · exact ⟨1, one_ne_zero, by simp [max_eq_left b]⟩
    · exact ⟨a 1, h.aux_sym_3958.ne 1, (max_eq_right b).symm⟩
  have b : ∀ i, u (a i / m) ≤ 1 := fun i => by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (u.ne_zero_iff.2 m0)), hm]; simpa using h.aux_decl_181 i u hu
  have e : aux_sym_68 D a j i = m ^ 2 * (a j / m * D (a i / m) - a i / m * D (a j / m)) := by
    obtain ⟨f, hf⟩ : ∃ f, a i = m * f := ⟨a i / m, by field_simp⟩
    obtain ⟨g, hg⟩ : ∃ g, a j = m * g := ⟨a j / m, by field_simp⟩
    rw [aux_sym_68, hf, hg, mul_div_cancel_left₀ _ m0, mul_div_cancel_left₀ _ m0]
    simp only [Derivation.leibniz, smul_eq_mul]; ring
  rw [e, map_mul, map_pow, hm]
  refine mul_le_of_le_one_right' (u.map_sub_le ?_ ?_) <;> rw [map_mul] <;>
    exact mul_le_one' (b _) (h.flow.reg u hu _ (b _))) la
theorem AuxNs1374.aux_sym_288 (h : AuxNs1374 D a la) (G : Set (ℕ × F)) (hG : G.Finite) : ∃ Φ : Frame D (a 1), Φ.AuxNs1035 G := by
  have l : ∀ i j, Le K (a 1) (a i - a j) 1 := fun i j w hw c hc =>
    w.map_sub_le ((h.1.le i i).1 w hw c hc) ((h.1.le j j).1 w hw c hc)
  have z : (0 : F) ∈ AuxNs1678 K (a 1) 3 := fun u _ => by simp
  obtain ⟨Φ, h1, -⟩ := h.2.2 G 1 0 1 0 0 hG (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by norm_num)) le_rfl
    (by have := l 2 3; rwa [h.1.one] at this) (l 0 1) (by simp) z z (fun w _ c _ => by simp)
  exact ⟨Φ, h1⟩
theorem AuxNs1374.aux_sym_8914 (h : AuxNs1374 D a la) : aux_sym_10736 K (a 1) := (h.aux_sym_288 ∅ Set.finite_empty).choose.aux_sym_8914
theorem AuxNs1374.aux_decl_285 [IsAlgClosed K] [CharZero K] (h2 : ‖(2 : K)‖ = 1 / 2) (h : AuxNs1374 D a la) [aux_sym_10736 K (a 1)] :
    ∃ C : aux_sym_190 K (a 1), (C.x : F) = a 0 ∧ (C.z : F) = a 2 ∧ (C.p : F) = aux_sym_9366 D a la 0 2 ∧ (C.z' : F) = aux_sym_9366 D a la 2 3 ∧
      ((aux_decl_268 K (a 1) * C.x' - C.x * C.t' : aux_sym_3833 K (a 1)) : F) = aux_sym_9366 D a la 0 1 := by
  haveI : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  have hs := h.1
  have q : ∀ i j, a j * aux_sym_9366 D a la i 3 - a i * aux_sym_9366 D a la j 3 = aux_sym_9366 D a la i j := fun i j => by
    simp only [aux_sym_9366, aux_sym_68, hs.one, Derivation.map_one_eq_zero]; ring
  have aux_sym_8291 : a 0 ^ 8 + 1 = a 1 ^ 8 + a 2 ^ 8 := by simpa [hs.one] using hs.aux_sym_3958.eq
  let X : Fin 4 → aux_sym_3833 K (a 1) := fun i => ⟨a i, (hs.le i i).1.aux_sym_8363⟩
  let P : Fin 4 → Fin 4 → aux_sym_3833 K (a 1) := fun i j => ⟨aux_sym_9366 D a la i j, (hs.le i j).2.aux_sym_8363⟩
  refine ⟨⟨X 0, X 2, P 0 3, P 1 3, P 2 3, P 0 2, Subtype.ext (q 0 2).symm, hs.aux_decl_181 0, hs.aux_decl_181 2, hs.aux_decl_187 0 3, hs.aux_decl_187 1 3,
    hs.aux_decl_187 2 3, hs.aux_decl_187 0 2, ?_, ?_, Subtype.ext aux_sym_8291, Subtype.ext ?_, hs.speed.aux_sym_344 h2 one_pos, h2, h.2.1, fun L hL => ?_,
    ?_⟩, rfl, rfl, rfl, rfl, q 0 1⟩
  · have := hs.aux_decl_187 0 1
    rw [← q 0 1] at this; exact this
  · have := hs.aux_decl_187 1 2
    rw [← q 1 2] at this; exact this
  · show a 0 ^ 7 * aux_sym_9366 D a la 0 3 = a 1 ^ 7 * aux_sym_9366 D a la 1 3 + a 2 ^ 7 * aux_sym_9366 D a la 2 3
    have := congrArg D aux_sym_8291
    simp only [map_add, Derivation.leibniz_pow, Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_ofNat, Nat.add_one_sub_one] at this
    simp only [aux_sym_9366, aux_sym_68, hs.one, Derivation.map_one_eq_zero]
    linear_combination (1 / 8 * (ι la)⁻¹) * this
  · obtain ⟨Φ, hΦ⟩ := h.aux_sym_288 _ (of_list_lem_67 L)
    obtain ⟨o, b⟩ := Frame.aux_sym_10975 hΦ hL
    exact ⟨_, b⟩
  · rintro L μ π s y₀ y₁ hL ⟨c, hc⟩ m1 aux_sym_1112 aux_sym_9946 aux_sym_3185 g1 g2 aux_sym_8362
    have aux_sym_6833 : aux_sym_6 π = ‖c‖ := by rw [aux_sym_6, hc, aux_eq_lem_7830]
    have p0 : 0 < ‖c‖ := ((aux_sym_3290 _).trans_lt aux_sym_8362).trans_eq aux_sym_6833
    have c0 : ι c ≠ 0 := (map_ne_zero _).2 (norm_pos_iff.1 p0)
    have e : ι (-1) * aux_sym_2758 a ^ 2 * aux_sym_9366 D a la 0 2 / 2 - a 1 ^ 7 * y₀ - y₁ =
        (aux_sym_6713 (X 0) (X 2) * P 0 2 - π * s - aux_decl_268 K (a 1) ^ 7 * y₀ - y₁ : aux_sym_3833 K (a 1)) + ι c * s := by
      show _ = ((a 0 ^ 4 + 1 - a 1 ^ 4 - a 2 ^ 4) * (a 2 ^ 4 - 1) + (a 0 ^ 4 - a 1 ^ 4) * a 1 ^ 4 - (a 2 ^ 4 - 1)) *
        aux_sym_9366 D a la 0 2 - π * s - a 1 ^ 7 * y₀ - y₁ + _
      rw [hc, map_neg, map_one, aux_sym_2758]
      linear_combination (-aux_sym_9366 D a la 0 2 / 2) * aux_sym_8291
    rw [aux_lem_21375, norm_eq_lem_82, h2] at m1
    rw [(aux_sym_10149.aux_sym_121 2).aux_lem_30898, aux_lem_21375, norm_eq_lem_82, aux_sym_6833] at aux_sym_3185
    obtain ⟨Φ, hΦ, y, y', h3, h4, h5⟩ := h.2.2 (listDef_90 L) (aux_sym_6 μ) (-1) c y₀ y₁ (of_list_lem_67 L)
      (le_of_pow_le_pow_left₀ four_ne_zero (aux_sym_3290 _) (by rw [aux_eq_lem_16378 _ 4 1 (by norm_num), pow_one]; exact m1))
      (aux_lem_8509 _) (aux_lem_12193 aux_sym_1112) (aux_lem_12193 aux_sym_9946) (by rwa [mul_neg_one, norm_neg]) g1 g2
      (aux_lem_12193 (by rw [e, ← aux_sym_6833, ← hc]; exact ad aux_sym_8362.le (aux_le_lem_6500 π s)))
    obtain ⟨o, b⟩ := Frame.aux_sym_10975 hΦ hL
    refine ⟨_, b, _, _, Frame.aux_sym_8606.aux_sym_27 o h3, Frame.aux_sym_8606.aux_sym_27 o h4, fun v => ?_⟩
    have aux_sym_8407 := Φ.le v (aux_decl_268 K (a 1) ^ 7)
    rw [aux_sym_22.T, ← map_pow]
    refine ((aux_iff_lem_1374 (Φ.le v s) (Valuation.map_add_le _ (aux_lem_563 aux_sym_8407 (h3.le v)) (h4.le v))).2 ?_).trans
      ((aux_eq_lem_9732 (aux_lem_563 aux_sym_8407 (h3.le v)) (h4.le v)).trans (congrArg (· + _) (aux_eq_lem_8291 aux_sym_8407 (h3.le v))))
    have aux_sym_6691 := aux_iff_lem_1286.1 (show aux_sym_344 K (a 1) (_ / ι c) < 1 by rw [aux_eq_lem_6719, div_lt_one p0, ← aux_sym_6833]; exact aux_sym_8362) _ (Φ.aux_sym_3533 v)
    have aux_sym_5404 := Valuation.map_sub_lt _ (h5 v) aux_sym_6691
    rw [e, add_div, mul_div_cancel_left₀ _ c0] at aux_sym_5404
    convert aux_sym_5404 using 2
    show (s : F) - (a 1 ^ 7 * y v + y' v) = _
    ring

end aux_sym_5167.AuxNs1900
