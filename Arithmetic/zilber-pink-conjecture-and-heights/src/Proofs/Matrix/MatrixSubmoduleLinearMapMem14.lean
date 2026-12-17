import Proofs.Padic.PadicMatrixSubmoduleEq3
import Proofs.NumberField.NumberFieldPolyMatrixMem4
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyMem16

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.E7
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_2639 aux_sym_6671.E aux_sym_6671.E.AuxNs2752 aux_sym_6671.Top.U Module aux_sym_6671.aux_sym_2902 IsUltrametricDist Filter Topology
open aux_sym_6671.E.AuxNs4262 hiding aux_eq_lem_10227 aux_eq_lem_2050
open scoped aux_sym_6671.E.AuxNs4262
open W (aux_sym_8415 aux_sym_816 auxDef_194)
open aux_sym_7836 (aux_sym_10647)
open Algebra (adjoin)
section
variable {l : ℕ} [Fact l.Prime] {D₀ D : AuxStruct54} {ι : aux_sym_3340 D₀ D} {C : D₀.AuxNs171} {k : AuxStruct297} {y : aux_sym_3583 D₀.n ℝ} {g : aux_sym_5046 D₀.n ℚ_[l]}
theorem aux_mem_lem_1689 (aux_sym_6360 : auxDef_13449) (n : ∀ u, AuxNs181 C k y u → aux_sym_2711 (l ^ 2) (u (l ^ 2)) 1) (m : g ∈ aux_sym_6952 l C k y) :
    ∃ a, aux_sym_5128 D₀.L g a ∧ g ∈ adjoin ℚ_[l] {ad D₀.L ℚ_[l] a} :=
  let ⟨⟨a, p⟩, q⟩ := aux_sym_6360 _ D₀.L l g ⟨_, D₀.mem⟩ (aux_lem_3888 m)
  ⟨a, p, (q a p).2.2 (aux_lem_33421 (j := 0) (norm_le_lem_80 (fun u v => ⟨_, aux_sym_17 2, dvd_rfl, n u v⟩) m))⟩
theorem aux_eq_lem_968 (x : aux_sym_1042 ι) {u : auxDef_144 D₀.n l} (a : u ∈ aux_sym_2706 l D₀.L ⊓ aux_sym_3383 l D₀.L) : ∃ u' ∈ aux_sym_2706 l D.L ⊓ aux_sym_3383 l D.L, u'.1 = x.ex _ u.1 :=
  let ⟨u', p, q⟩ := aux_eq_lem_7210 (x.of_prime_lem_125 a.2.2 (aux_iff_lem_1953.1 a.1))
  ⟨u', ⟨p, p.1, q ▸ x.aux_mem_lem_2058 a.2.2⟩, q⟩
theorem aux_eq_lem_12279 (a : aux_sym_5717 D₀.L g) (b : aux_sym_9993 D₀ g) : ∃ u ∈ aux_sym_2706 l D₀.L ⊓ aux_sym_3383 l D₀.L, u.1 = g :=
  let ⟨u, p, q⟩ := aux_eq_lem_7210 a
  ⟨u, ⟨p, p.1, q ▸ aux_iff_lem_606.1 b⟩, q⟩
theorem aux_lem_33026 (aux_sym_6360 : auxDef_13449) (t1 : auxDef_10135) (x : aux_sym_1042 ι) {𝔱} (a : D₀.aux_sym_7570 𝔱 y) (c : D₀.aux_sym_5619 𝔱 = 𝔱) {t : aux_sym_5046 D.n ℚ} (h : aux_sym_10576 D.L t)
    (f : ∀ a ∈ 𝔱, t *ᵥ ι *ᵥ a = ι *ᵥ a) (n : ∀ u, AuxNs181 C k y u → aux_sym_2711 (l ^ 2) (u (l ^ 2)) 1) (m : g ∈ aux_sym_6952 l C k y) :
    Commute (x.ex _ g) (aux_sym_274 t) := by
  obtain ⟨b, p, q⟩ := aux_mem_lem_1689 aux_sym_6360 n m
  have u := submodule_mem_lem_28 (U := 𝔱) (y := b) fun s v => LT.A.K.aux_eq_zero_lem_1820 (aux_eq_zero_lem_641 p (aux_eq_lem_15115 t1 m (aux_mem_lem_482 c a.2.2) v))
  rw [c] at u
  have e : aux_sym_274 t *ᵥ aux_sym_3042 ℚ_[l] ι *ᵥ b = aux_sym_3042 ℚ_[l] ι *ᵥ b := (Submodule.span_le (p := LinearMap.eqLocus ((aux_sym_3042 ℚ_[l] t).mulVecLin ∘ₗ
    (aux_sym_3042 ℚ_[l] ι).mulVecLin) (aux_sym_3042 ℚ_[l] ι).mulVecLin)).2 (Set.image_subset_iff.2 fun s v => show aux_sym_3042 ℚ_[l] t *ᵥ aux_sym_3042 ℚ_[l] ι *ᵥ aux_sym_10744 _ s = aux_sym_3042 ℚ_[l] ι *ᵥ aux_sym_10744 _ s by
      rw [aux_sym_2247, aux_sym_2247, f s v]) u
  exact (Algebra.commute_of_mem_adjoin_singleton_of_commute (x.aux_mem_lem_63 q) ((of_ring_hom_lem_115 (Rat.castHom ℚ_[l]) h _).trans
    (congrArg (ad D.L _ · * _) e))).symm
theorem aux_lem_357 {n : ℕ} {L : MatrixSumStruct n} {γ w g g₀ W : auxDef_144 n l} {r : ℝ} (a : g ∈ aux_sym_2706 l L) (b : g₀ ∈ aux_sym_2706 l L) (c : w ∈ aux_sym_2706 l L) (d : W ∈ aux_sym_2706 l L)
    (p : ‖g.1 * γ.1 - g₀.1‖ ≤ r) (q : ‖W.1 - w.1‖ ≤ r) : ‖(γ * w * (g⁻¹ * W * (w⁻¹ * (g₀ * w)))⁻¹).1 - 1‖ ≤ r := by
  have k := inv_mem (mul_mem (mul_mem (inv_mem a) d) (mul_mem (inv_mem c) (mul_mem b c)))
  have e : (γ * w).1 - (g⁻¹ * W * (w⁻¹ * (g₀ * w))).1 = g⁻¹.1 * ((g.1 * γ.1 - g₀.1) * w.1 - (W.1 - w.1) * (w⁻¹ * (g₀ * w)).1) := by
    simp only [Units.val_mul, mul_sub, sub_mul, mul_assoc, Units.inv_mul_cancel_left, Units.mul_inv_cancel_left]
    abel
  rw [Units.val_mul, ← (g⁻¹ * W * (w⁻¹ * (g₀ * w))).mul_inv, ← sub_mul, e]
  refine (aux_sym_10648 k.2.1 _).trans ((aux_sym_1545 a.2.2 _).trans (aux_sym_9805 (b := 0) ?_ ?_))
  · rw [sub_zero]; exact (aux_sym_10648 c.2.1 _).trans p
  · rw [zero_sub, norm_neg]; exact (aux_sym_10648 (mul_mem (inv_mem c) (mul_mem b c)).2.1 _).trans q
end

set_option maxHeartbeats 1000000 in
theorem aux_lem_33400 (aux_sym_2926 : aux_sym_2962.MatrixSubmoduleNs20.aux_sym_10117) (aux_sym_3555 : aux_sym_9078.auxDef_12687) (aux_sym_1247 : aux_sym_9078.AuxNs459) (sp : auxDef_11408) (aux_sym_4002 : auxDef_5492) (t1 : auxDef_10135) (aux_sym_3795 : auxDef_306) (aux_sym_8421 : aux_sym_3388) (m0 : aux_sym_67)
    (aux_sym_6198 : E.auxDef_6171) (ul : primeCoprimeDef_9) (aux_sym_2728 : auxDef_9143) (aux_sym_4293 : AuxNs539) (aux_sym_6360 : auxDef_13449) (aux_sym_4045 : auxDef_8059) (aux_sym_1303 : aux_sym_6929.complexFinsetCardDef_5) {S : aux_sym_10109} (aux_sym_2416 : aux_sym_10278.complexLogFinsetDef_2 S) (hm : finrankDef_56 S) :
    coprimeNormExpDef S := by
  intro D₀ U₀ y k l _ p v E x w 𝔱 W st D ι ε t W' 𝔥 𝔰 h Z M aux_sym_2344 _ aux_sym_9946 aux_sym_9701 aux_sym_2765
  classical
  obtain ⟨⟨aux_sym_10448, ⟨Y, aux_sym_10091⟩, pl, aux_sym_4680⟩, ⟨ht, aux_sym_2141, lt, aux_sym_8806, h_step_1259, lw', aux_sym_5892⟩, ⟨⟨ε', aux_sym_671, aux_sym_8995, h_step_6556⟩, h_step_21970, h_step_37715⟩, aux_sym_10434, fs, aux_sym_7014, -, aux_sym_2634, aux_sym_4070⟩ := aux_sym_2344
  obtain ⟨aux_sym_6249⟩ := nonempty_of_submodule_lem aux_sym_10091 aux_sym_4680
  have hι : D₀.Hom D ι := ⟨aux_sym_10091.2.2.1, aux_sym_10091.2.2.2.1⟩
  obtain ⟨W, kw, rfl⟩ := aux_eq_lem_12279 (aux_lem_7815 st) (aux_lem_8646 aux_sym_3795 st)
  obtain ⟨W', -, rfl⟩ := aux_eq_lem_7210 h_step_1259
  have h_step_35953 : aux_sym_6249.ex _ W.1 = W'.1 := aux_sym_6249.aux_eq_lem_10596 kw.2.2 (aux_iff_lem_606.1 lw') aux_sym_5892
  obtain ⟨t, rfl⟩ := aux_sym_2141.isUnit
  rw [show W'.1 * aux_sym_274 t.1 * W'.1⁻¹ = (W' * aux_sym_6929.aux_sym_8265 l t * W'⁻¹).1 by rw [← coe_units_inv]; rfl] at h_step_21970 h_step_37715 fs
  have aux_sym_626 : t ∈ aux_sym_6929.Q D := aux_lem_15541 ht (aux_iff_lem_1560.2 fun ω u => Matrix.map_injective (Rat.cast_injective (α := ℚ_[l]))
    ((eq_of_matrix_lem_643 _ _).trans ((lt ω u).trans (eq_of_matrix_lem_643 _ _).symm)))
  have hw : W' ∈ aux_sym_3383 l D.L := ⟨h_step_1259.1.2, aux_iff_lem_606.1 lw'⟩
  have hT := mul_mem (mul_mem hw (aux_mem_lem_289 aux_sym_626)) (inv_mem hw)
  have h_step_46119 : IsOfFinOrder (W' * aux_sym_6929.aux_sym_8265 l t * W'⁻¹).1 := by
    obtain ⟨N, aux_sym_3759, e⟩ := isOfFinOrder_iff_pow_eq_one.1 aux_sym_2141
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨N, aux_sym_3759, ?_⟩
    rw [← Units.val_pow_eq_pow_val, conj_pow, ← map_pow, show t ^ N = 1 from Units.ext e, map_one, mul_one, mul_inv_cancel, Units.val_one]
  have t0 : t ≠ 1 := fun z => h_step_37715.elim fun a u => u (by simp [z])
  obtain ⟨d, dt⟩ : ∃ d, aux_sym_10647 d t.1 := let ⟨d, A, B, p, q⟩ := aux_lt_lem_165 t.1 t.1⁻¹
    ⟨d, p, ((isUnit_iff_isUnit_det _).1 t.isUnit).ne_zero, A, B, q⟩
  obtain ⟨h_step_42991, aux_sym_9982, aux_sym_3354, aux_sym_1771⟩ := st.pt
  obtain ⟨k₁, aux_sym_5336, aux_sym_7635, n1⟩ := aux_sym_4045 D₀ _ k y _ h_step_42991 (aux_sym_17 (l := l) 2)
  obtain ⟨k₂, aux_sym_5555, aux_sym_4725, aux_sym_6544⟩ := aux_sym_4045 D₀ _ k₁ x _ (aux_lem_15314 aux_sym_9982 aux_sym_5336 aux_sym_7635.2.1) (aux_sym_17 (l := l) 2)
  obtain ⟨η, hη⟩ := aux_exists_lem_182 (aux_lem_15314 aux_sym_7635 aux_sym_5555 aux_sym_4725.2.1)
  obtain ⟨k', aux_sym_3657, -, aux_sym_5959, -⟩ := (hm D₀ D ι hι).choose_spec y k₂ η (aux_lem_15314 aux_sym_7635 aux_sym_5555 aux_sym_4725.2.1) hη
  have aux_sym_2730 := aux_sym_5336.trans (aux_sym_5555.trans aux_sym_3657)
  refine ⟨k', aux_sym_2730, aux_sym_5959, fun c X₀ => ?_⟩
  have aux_sym_6833 := PadicMatrixNs4.aux_sym_6833 sp aux_sym_10448
  have h_step_32988 := (Fact.out : l.Prime).two_le
  have aux_sym_6587 : ∀ β ∈ aux_sym_3254 D l M, β ∈ aux_decl_292 D.L ℚ := fun β u => aux_iff_lem_1560.2 (ul D l M Fact.out aux_sym_9946 aux_sym_9701 β u)
  have h_step_53079 := aux_sym_3892.2 pl.1.2.1
  have c' := aux_sym_3892.2 aux_sym_671.1.2.1
  have b' := (PadicMatrixNs4.aux_sym_424 one_pos.le).1 aux_sym_671.2
  have h_step_39911 : ∀ a ∈ 𝔥, ε' *ᵥ a = a := fun a u =>
    (linear_map_iff_lem_3 aux_sym_671.1.1).1 ((h_step_6556.trans_le ((Submodule.span_le (p := LinearMap.range ε'.mulVecLin)).2 fun _ ⟨_, _, _, _, r⟩ => ⟨_, r.symm⟩)) u)
  have aux_sym_4428 : ∀ g ∈ aux_sym_6952 l (S.C D₀) k' y, ∀ a ∈ 𝔥, aux_sym_6249.ex _ g *ᵥ a ∈ 𝔥 := fun g u => h_step_6556.trans_le ((Submodule.span_le
    (p := 𝔥.comap (aux_sym_6249.ex _ g).mulVecLin)).2 fun _ ⟨ω, q, a, m, r⟩ => h_step_6556.ge (Submodule.subset_span ⟨ω, q, _, aux_mem_lem_165 aux_sym_3795 (aux_lem_32218 aux_sym_2730 u) a m, by
      have e := aux_iff_lem_606.1 (aux_lem_11543 aux_sym_3795 u)
      rw [r, mulVecLin_apply, mulVec_mulVec, aux_iff_lem_389.1 (aux_sym_6249.aux_mem_lem_2058 e) _ c', ← mulVec_mulVec, mulVec_mulVec _ (aux_sym_6249.ex _ g),
        aux_iff_lem_606.2 (aux_sym_6249.aux_mem_lem_2058 e) ω q, ← mulVec_mulVec, mulVec_mulVec a, show aux_sym_6249.ex ℚ_[l] g * aux_sym_2639.aux_sym_7848 (l := l) ι = aux_sym_2639.aux_sym_7848 (l := l) ι * g from aux_sym_6249.aux_eq_lem_16650 e, ← mulVec_mulVec]⟩))
  have off : ∀ b, ε *ᵥ b = b → ∀ v, ε *ᵥ v = 0 → ad D.L _ b *ᵥ v = 0 := fun b u v z => by rw [← u, aux_eq_lem_12483 h_step_53079, z, mulVec_zero]
  have pa : ∀ g ∈ aux_sym_6952 l (S.C D₀) k' y, aux_sym_6249.ex _ g ∈ adjoin ℚ_[l] (ad D.L ℚ_[l] '' ↑(wt D.L h 0 ⊓ aux_sym_9307 D.L 𝔰 ⊔ ⨆ i > 0, wt D.L h i)) :=
    fun g u => by
      obtain ⟨a, p, q⟩ := aux_mem_lem_1689 aux_sym_6360 n1 (aux_lem_32218 (aux_sym_5555.trans aux_sym_3657) u)
      refine Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_image_of_mem _ ?_)) (aux_sym_6249.aux_mem_lem_63 q)
      have z : ε *ᵥ (aux_sym_3042 _ ι *ᵥ a - ε *ᵥ aux_sym_3042 _ ι *ᵥ a) = 0 := by rw [mulVec_sub, mulVec_mulVec _ ε ε, pl.1.1, sub_self]
      rw [← add_sub_cancel (ε *ᵥ aux_sym_3042 _ ι *ᵥ a) (aux_sym_3042 _ ι *ᵥ a)]
      exact add_mem (aux_sym_4070 a (lie_mem' (aux_lem_32218 aux_sym_2730 u) p)) (Submodule.mem_sup_left ⟨aux_sym_4381.2 (off _ (fs h (.inl rfl)).1 _ z),
        aux_iff_lem_1782.2 fun b m => LT.A.K.aux_eq_zero_lem_1820 (off _ (fs b (.inr m)).1 _ z) ▸ zero_mem _⟩)
  obtain ⟨lam, cl, h_step_53604, e, e0, aux_sym_3428, wl⟩ := lt_of_coprime_lem_7 aux_sym_2926 aux_sym_3555 aux_sym_1247 aux_sym_6833 (by omega) aux_sym_9701 aux_sym_10434
  obtain ⟨c₁, sg⟩ := sig aux_sym_6198 aux_sym_6833 ⟨aux_sym_9701, pl, ul D l M Fact.out aux_sym_9946 aux_sym_9701⟩ (by omega) aux_sym_2765 cl aux_sym_3428 (fun v z => ⟨by
    simpa using wl 0 v (aux_sym_4381.2 (off _ (fs h (.inl rfl)).1 v z)), off _ (fs Z (.inr aux_sym_7014)).1 v z⟩) aux_sym_2634
  obtain ⟨C₁, aux_sym_8407⟩ := aux_sym_2728 _ D.L l h Z 𝔰 _ lam e e0 aux_sym_10434 wl ⟨Units.isUnit _, hT.1⟩ (fun a u => (fs a u).2) aux_sym_7014 aux_sym_2634
  obtain ⟨C₂, aux_sym_6691⟩ := aux_sym_2728 _ D.L l h Z 𝔰 _ lam e e0 aux_sym_10434 wl ⟨Units.isUnit _, (inv_mem hT).1⟩ (fun a u =>
    (congrArg _ (fs a u).2).symm.trans (by rw [mulVec_mulVec, Units.inv_mul, one_mulVec])) aux_sym_7014 aux_sym_2634
  obtain ⟨s₀, hs⟩ := pow_unbounded_of_one_lt (max C₁ C₂) (PadicMatrixNs4.aux_decl_269 (l := l))
  obtain ⟨r, aux_sym_2837, h_step_6201⟩ := aux_sym_204 l aux_sym_2926 aux_sym_6833
  obtain ⟨d₀, c₄, cn⟩ := aux_sym_4293 _ D.L l 𝔥 _ ⟨_, D.mem⟩ ⟨Units.isUnit _, hT.1⟩ h_step_46119 h_step_21970 h_step_37715 r aux_sym_2837
  obtain ⟨c₀, rr, z, aux_sym_5848⟩ := aux_sym_2416 D₀ st.aux_sym_10990.2.1 D.n
  obtain ⟨⟨w₀, em, -⟩, -⟩ := aux_sym_5848 D ι (Y + 3) 3 aux_sym_10448 le_rfl (aux_lem_5329 aux_sym_10091 (by omega) (by omega)) three_pos dvd_rfl (by omega)
  obtain ⟨C, aux_sym_905⟩ := finset_card_eq_of_complex_lem aux_sym_1303 ul em (d * l ^ s₀) c' aux_sym_671.1.1 b' h_step_39911 (aux_iff_lem_389.1 hT.2 _ c')
  obtain ⟨J, aux_sym_6704⟩ : ∃ J, J = c₁ * (6 * c + 2) + 1 := ⟨_, rfl⟩
  obtain ⟨m, m0', hn⟩ := aux_sym_373 (Fact.out : l.Prime).one_lt (c₄ * c₄ * C + 1) (15 + J * l + ⌈X₀⌉₊ + (Y + 1)) (c + 1)
  obtain ⟨α₀, a0, A, A1, A2, aux_sym_8971⟩ := sg ((6 * c + 1) * m) _ (pow_pos (aux_sym_6612 (l := l)) m) norm_le_lem_312
  obtain ⟨⟨s₁, s1, s1'⟩, s₂, s2, s2'⟩ := cn m
  have aux_sym_6384 : c₁ * ((6 * c + 1) * m + 1) ≤ J * m ∧ m ≤ J * m := by
    have := Nat.mul_le_mul_left c₁ m0'
    constructor <;> nlinarith [Nat.zero_le (c₁ * c * m)]
  have aux_sym_10624 : 15 + J * m * l + ⌈X₀⌉₊ + (Y + 1) ≤ (15 + J * l + ⌈X₀⌉₊ + (Y + 1)) * m := by
    nlinarith [Nat.mul_le_mul_left ⌈X₀⌉₊ m0', Nat.mul_le_mul_left Y m0']
  generalize (15 + J * l + ⌈X₀⌉₊ + (Y + 1)) * m = X at hn aux_sym_10624
  generalize J * m = j at aux_sym_6384 aux_sym_10624
  have aux_sym_2908 : Real.log ((15 * l ^ j : ℕ) : ℝ) ≤ X := by
    rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    refine (add_le_add (Real.log_le_self (by positivity)) (mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity))
      (by positivity))).trans ?_
    exact_mod_cast (by omega : 15 + j * l ≤ X)
  have aux_sym_8253 : ∀ β ∈ A, aux_sym_10647 (l ^ j) β := fun β u => aux_lem_23151 (A2 β u).2.1 (pow_dvd_pow l aux_sym_6384.1) (aux_sym_17 j)
  have p1 : 0 < 15 * l ^ j := Nat.mul_pos (by decide) (aux_sym_17 j)
  refine ⟨X, (Nat.le_ceil X₀).trans (Nat.cast_le.2 (by omega)), aux_decl_973 m 𝔥, 15 * l ^ m, j, A.image (· * ι), _, s₂.card * C, α₀, a0,
    ⟨aux_sym_10448, le_rfl, aux_lem_28802 aux_sym_6384.2, by exact_mod_cast (by omega : 2 ≤ X), aux_sym_2908, le_trans ?_ aux_sym_2908, ι, Y + 1, aux_lem_5329 aux_sym_10091 (by omega) (by omega),
      Nat.cast_le.2 (by omega), fun α u => ?_⟩, aux_lem_28802 le_rfl, mul_dvd_mul_left 15 (pow_dvd_pow l aux_sym_6384.2), aux_sym_2804 m0 (fun g u => ?_)
      (Nat.mul_pos (by decide) (aux_sym_17 m)) (Dvd.dvd.mul_right (by decide) _) (dvd_mul_left _ _), aux_sym_905 m s₂ _ s2' ?_, ?_, ?_, fun s α u v q =>
        let ⟨γ, g, β, b, e⟩ := aux_sym_8971 s α u v q; ⟨γ, g, _, Finset.mem_image_of_mem _ b, by rw [e, Matrix.mul_assoc]⟩⟩
  · have := (Finset.card_image_le (f := (· * ι))).trans (A1.trans (Nat.pow_le_pow_right (by omega) aux_sym_6384.1))
    exact Real.log_le_log (Nat.cast_pos.2 (Finset.card_pos.2 (Finset.insert_nonempty _ _)))
      (Nat.cast_le.2 ((Finset.card_insert_le _ _).trans (by omega)))
  · obtain ⟨β, aux_sym_8407, aux_sym_6691, rfl⟩ : ∃ β ∈ aux_sym_3254 D l M, aux_sym_10647 (l ^ j) β ∧ α = β * ι := (Finset.mem_insert.1 u).elim (fun e => ⟨_, aux_mem_lem_1615 PadicMatrixNs4.aux_sym_17
      (one_mem _), aux_lem_23151 (aux_lem_28295 1) (one_dvd _) (aux_sym_17 j), e.trans ((congrArg (· * ι) aux_eq_lem_9070).trans (Matrix.one_mul ι)).symm⟩) fun u =>
        let ⟨β, b, e⟩ := Finset.mem_image.1 u; ⟨β, (A2 β b).1, aux_sym_8253 β b, e.symm⟩
    exact submodule_eq_lem_34 aux_sym_6249 (aux_lem_5329 aux_sym_10091 le_rfl Y.le_succ) aux_sym_4680 aux_sym_8407.1 (aux_sym_6587 β aux_sym_8407) (aux_lem_23151 aux_sym_6691 (dvd_mul_left _ _) p1)
  · obtain ⟨g, u', rfl⟩ := aux_eq_lem_8399 aux_sym_4002 aux_sym_3795 aux_sym_8421 aux_sym_6249 hι (st.aux_sym_10990.2.2.1 ▸ st.aux_sym_10990.1.1) (aux_lem_15314 h_step_42991 aux_sym_2730 aux_sym_5959.2.1) u
    exact aux_sym_4428 g u'
  · rintro _ ⟨_, aux_sym_692, γ₀, aux_sym_6713, u, u₀, ⟨σ, f, mu⟩, ⟨σ₀, f₀, h_step_48375⟩, cg, rfl⟩
    obtain ⟨β, ub, rfl⟩ := Finset.mem_image.1 aux_sym_692
    obtain ⟨h_step_50005, -, s, κ, aux_sym_6682, h_step_29649, h_step_34223, h_step_965⟩ := A2 β ub
    have aux_sym_3338 := aux_sym_8253 β ub
    obtain ⟨b, rfl⟩ := (isUnit_iff_isUnit_det β).2 aux_sym_3338.2.1.isUnit
    have aux_sym_7763 := (st.aux_sym_3262 (3 * j)).1
    obtain ⟨γ', h_step_37974, h_step_44019, h_step_25928⟩ := aux_eq_lem_11985 l ul aux_sym_6249 hι (mul_mem aux_sym_6713 aux_sym_7763)
    obtain ⟨g, tg⟩ := aux_exists_lem_238 (l := l) mu
    obtain ⟨g₀, h_step_23685⟩ := aux_exists_lem_238 (l := l) h_step_48375
    have aux_sym_9945 : g ∈ aux_sym_6952 l (S.C D₀) k' y := ⟨u, ⟨σ, f, mu⟩, tg⟩
    have h_step_11030 : g₀ ∈ aux_sym_6952 l (S.C D₀) k' _ := ⟨u₀, ⟨σ₀, f₀, h_step_48375⟩, h_step_23685⟩
    obtain ⟨g, aux_sym_9338, rfl⟩ := aux_eq_lem_12279 (aux_lem_3888 aux_sym_9945) (aux_lem_11543 aux_sym_3795 aux_sym_9945)
    obtain ⟨g₀, h_step_21360, rfl⟩ := aux_eq_lem_12279 (aux_lem_3888 h_step_11030) (aux_lem_11543 aux_sym_3795 h_step_11030)
    have aux_sym_3 : g⁻¹.1 ∈ aux_sym_6952 l (S.C D₀) k' y := let ⟨_, a, b⟩ := aux_eq_lem_14744 aux_sym_9945; Units.inv_eq_of_mul_eq_one_left b ▸ a
    have mv := aux_mem_lem_1743 aux_sym_7763 aux_sym_3354.1 h_step_11030
    rw [← aux_eq_lem_16539, ← aux_eq_lem_16539, map_inv, ← Units.val_mul, ← Units.val_mul] at mv
    have kl : ∀ γ ∈ D₀.aux_sym_5807 3, primeDef_95 l γ ∈ aux_sym_2706 l D₀.L ⊓ aux_sym_3383 l D₀.L := fun γ u =>
      ⟨aux_mem_lem_938 u, aux_mem_lem_289 (aux_lem_15541 (g := aux_sym_6929.aux_sym_9587 γ) (aux_mem_lem_1615 two_pos u).1 (aux_mem_lem_1136 ul u))⟩
    have aux_sym_3308 : l ^ (3 * j) ∣ (15 * l ^ j) ^ 3 := by rw [mul_pow, ← pow_mul, mul_comm j]; exact dvd_mul_left _ _
    have p0 : 0 ≤ ‖(l : ℚ_[l])‖ ^ (3 * j) := by positivity
    have h_step_30854 := aux_lem_357 (γ := primeDef_95 l γ₀) aux_sym_9338.1 h_step_21360.1 (kl _ aux_sym_7763).1 kw.1 (aux_sym_9805 (aux_sym_9805 (by
      rw [aux_eq_lem_16539, aux_eq_lem_6734, ← sub_mul]
      exact (aux_sym_10648 (nz γ₀.1) _).trans ((aux_sym_10707 p0).2 (norm_le_lem_88 mu tg (pow_pos p1 3) aux_sym_3308 aux_sym_6933))) ((aux_sym_10707 p0).2 (norm_iff_lem_24.1 (aux_sym_9260 aux_sym_3308 cg))))
        ((norm_sub_rev _ _).trans_le ((aux_sym_10707 p0).2 (norm_le_lem_88 h_step_48375 h_step_23685 (pow_pos p1 3) aux_sym_3308 aux_sym_6933))))
      (by rw [aux_eq_lem_16539]; exact (aux_sym_10707 p0).2 ((aux_lem_26026 st).aux_sym_3679 (aux_lem_3447 (fun j => (st.aux_sym_3262 j).2.1) _)))
    have aux_sym_4640 := mul_mem (inv_mem (kl _ aux_sym_7763)) (mul_mem h_step_21360 (kl _ aux_sym_7763))
    generalize (primeDef_95 l (w (3 * j)))⁻¹ * (g₀ * primeDef_95 l (w (3 * j))) = v₀ at mv h_step_30854 aux_sym_4640
    have aux_sym_5736 := inv_mem aux_sym_9338
    have h_step_6196 := mul_mem (mul_mem (kl _ aux_sym_6713) (kl _ aux_sym_7763)) (inv_mem (mul_mem (mul_mem aux_sym_5736 kw) aux_sym_4640))
    rw [← aux_eq_lem_16539, map_mul, ← inv_mul_cancel_right (primeDef_95 l γ₀ * _) (g⁻¹ * W * v₀)] at h_step_25928
    generalize primeDef_95 l γ₀ * primeDef_95 l (w (3 * j)) * (g⁻¹ * W * v₀)⁻¹ = h_step_20693 at h_step_30854 h_step_6196 h_step_25928
    obtain ⟨ν, aux_sym_5277, h_step_53381⟩ := aux_eq_lem_968 aux_sym_6249 h_step_6196
    obtain ⟨g', g1, g2⟩ := aux_eq_lem_968 aux_sym_6249 aux_sym_5736
    obtain ⟨v', -, v2⟩ := aux_eq_lem_968 aux_sym_6249 aux_sym_4640
    rw [Units.val_mul, aux_sym_6249.aux_eq_lem_6110 h_step_6196.2.2 (mul_mem (mul_mem aux_sym_5736 kw) aux_sym_4640).2.2, Units.val_mul, aux_sym_6249.aux_eq_lem_6110 (mul_mem aux_sym_5736 kw).2.2 aux_sym_4640.2.2,
      Units.val_mul, aux_sym_6249.aux_eq_lem_6110 aux_sym_5736.2.2 kw.2.2, h_step_35953, ← h_step_53381, ← g2, ← v2, ← mul_assoc, ← mul_assoc] at h_step_25928
    have aux_sym_10368 : ∀ x ∈ ({g'.1, g'.1⁻¹} : Set _), x ∈ adjoin ℚ_[l] (ad D.L ℚ_[l] '' ↑(wt D.L h 0 ⊓ aux_sym_9307 D.L 𝔰 ⊔ ⨆ i > 0, wt D.L h i)) := by
      rintro _ (rfl | rfl)
      · exact g2 ▸ pa _ aux_sym_3
      · rw [g2, inv_eq_right_inv (aux_sym_6249.aux_eq_lem_7269 aux_sym_5736.2.2 g.inv_mul)]
        exact pa _ aux_sym_9945
    have aux_sym_9551 : aux_sym_816 (b.1 * ι) (aux_sym_47 γ₀ (aux_sym_47 (w (3 * j)) x)) = aux_sym_816 (b * aux_sym_6929.aux_sym_9587 γ').1 (aux_sym_816 ι x) := by
      rw [← aux_sym_122.aux_sym_10662, ← aux_eq_lem_450, ← aux_eq_lem_8987, ← aux_eq_lem_8987, Matrix.mul_assoc, ← h_step_44019, ← Matrix.mul_assoc, Units.val_mul]
    refine ⟨aux_eq_lem_8987 b.1 ι _ ▸ h_step_50005.1.2 _ (hι.2 _ (aux_sym_9938 aux_sym_6713 (aux_sym_9938 aux_sym_7763 aux_sym_3354.1))), _, aux_lem_2095 c' aux_sym_671.1.1 b' h_step_39911 (aux_lem_15541 h_step_50005.1 (aux_sym_6587 _ h_step_50005)) aux_sym_626 h_step_37974 t0 aux_sym_3338
      ((PadicMatrixNs4.aux_iff_lem_142 h_step_50005).1 aux_sym_3338) dt m0' aux_sym_6384.2 h_step_29649 h_step_34223 (ext_iff_mulVec.2 fun v => by
        rw [← mulVec_mulVec, h_step_965 _ (by rw [mulVec_mulVec, aux_sym_8995, zero_mulVec]), mulVec_mulVec]) (Units.ext h_step_25928) aux_sym_5277.2 (by
          rw [h_step_53381, ← aux_sym_6249.aux_lem_30449, ← map_sub]; exact (aux_sym_6249.aux_lem_14433 _).trans h_step_30854) g1.2 ⟨g1.1, aux_lem_17999 (g2 ▸ aux_sym_4428 _ aux_sym_3)⟩
      (Units.ext (show Commute v'.1 (aux_sym_274 t.1) from v2 ▸ aux_lem_33026 aux_sym_6360 t1 aux_sym_6249 aux_sym_3354 aux_sym_1771 ht.1 aux_sym_8806 aux_sym_6544 (aux_lem_32218 aux_sym_3657 mv))) ?_, ?_⟩
    · rintro _ (rfl | rfl)
      · exact (aux_sym_10707 (by positivity)).2 fun i i' => (aux_sym_8407 _ (aux_iff_lem_1953.1 g1.1) aux_sym_10368 _ s aux_sym_6682 i i').trans ((le_max_left _ _).trans hs.le)
      · exact (aux_sym_10707 (by positivity)).2 fun i i' => (aux_sym_6691 _ (aux_iff_lem_1953.1 g1.1) aux_sym_10368 _ s aux_sym_6682 i i').trans ((le_max_right _ _).trans hs.le)
    · rw [aux_sym_9551, ← aux_eq_lem_8987, ← Units.val_mul, inv_mul_cancel_right, Units.val_mul, aux_eq_lem_8987, ← aux_eq_lem_8987 t.1]
      exact congrArg _ ((aux_lem_31391 (W := LinearMap.eqLocus (aux_sym_4062 (t.1 * ι)).mulVecLin (aux_sym_4062 ι).mulVecLin)).2 (fun b u => (eq_of_matrix_lem_481 _ b).trans
        ((congrArg aux_sym_8218 ((mulVec_mulVec _ _ _).symm.trans (aux_sym_8806 b u))).trans (eq_of_matrix_lem_481 _ b).symm)) aux_sym_3354.2.2)
  · have q : c₄ * c₄ * C * X ^ c < l ^ m := (Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_right (by omega) c.le_succ)).trans_lt hn
    have : c₄ * (s₂.card * C * X ^ c) < c₄ * (aux_decl_973 m 𝔥).relIndex (D.aux_sym_5807 3) :=
      calc c₄ * (s₂.card * C * X ^ c) ≤ c₄ * (c₄ * l ^ (m * d₀) * C * X ^ c) := by gcongr
        _ = c₄ * c₄ * C * X ^ c * l ^ (m * d₀) := by ring
        _ < l ^ m * l ^ (m * d₀) := Nat.mul_lt_mul_of_pos_right q (aux_sym_17 _)
        _ = l ^ (m * (d₀ + 1)) := by ring
        _ ≤ _ := s1.trans (Nat.mul_le_mul_left _ (h_step_6201 𝔥 m s₁ s1'))
    exact_mod_cast Nat.lt_of_mul_lt_mul_left this
  · have q : X < l ^ m := ((Nat.le_self_pow c.succ_ne_zero X).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))).trans_lt hn
    have q' : 15 * l ^ m + X + 2 ≤ l ^ (m + 5) := by
      have := Nat.mul_le_mul_left (l ^ m) (Nat.pow_le_pow_left h_step_32988 5)
      rw [pow_add]
      omega
    have : (15 * l ^ m + X + 2) ^ c < l ^ ((6 * c + 1) * m) := (Nat.pow_le_pow_left q' c).trans_lt (by
      rw [← pow_mul]
      exact Nat.pow_lt_pow_right h_step_32988 (by nlinarith [Nat.mul_le_mul_left c m0']))
    exact_mod_cast this
end aux_sym_6671.E7
