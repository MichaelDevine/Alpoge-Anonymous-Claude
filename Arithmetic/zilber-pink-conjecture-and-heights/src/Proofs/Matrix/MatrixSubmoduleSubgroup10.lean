import Proofs.Padic.PadicMatrixSubmoduleLe2
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly157

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open aux_sym_4729.X
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929.AuxNs5903
open Matrix Finset AuxNs2578 AuxNs5426 AuxNs5756 AuxNs6250 aux_sym_6671.L
open aux_sym_10278 (aux_sym_9701 aux_sym_8639)
open W (aux_sym_816 aux_sym_1372)
open aux_sym_7836 (aux_sym_10647)
variable {D D' : AuxStruct54} {i : AuxStruct101 D D'} {c q c₁ C C' q₁ : ℕ} {s : AuxNs2662 i c q} {τ : aux_sym_5232 s} (κ : AuxNs6178 τ c₁ C C' q₁)
set_option maxHeartbeats 800000 in
theorem aux_lem_12062 [aux_sym_4729.T.Sc] (aux_sym_6198 : aux_sym_6671.aux_sym_6929.T.aux_sym_8085) (aux_sym_6682 : aux_sym_6671.aux_sym_6929.T.aux_sym_7659) (sc : aux_sym_6671.aux_sym_6929.T.aux_sym_3096) (aux_sym_9945 : aux_sym_6671.aux_sym_6929.T.auxDef_4130) (aux_sym_2094 : coprimeNormDef) (ex : auxDef_10730) (aux_sym_7617 : auxDef_7153) : aux_sym_6671.aux_sym_6929.T.auxDef_11956 := by
  intro c c₁
  obtain ⟨a₁, aux_sym_6198⟩ := aux_sym_6198 c c₁
  obtain ⟨a₂, aux_sym_6682⟩ := aux_sym_6682 c c₁
  obtain ⟨a₃, sc⟩ := sc c c₁
  obtain ⟨cm, aux_sym_9945⟩ := aux_sym_9945 (c₁ + 1)
  refine ⟨a₁ + a₂ + a₃, fun C C' hC => ?_⟩
  obtain ⟨aux_sym_5702, aux_sym_6198⟩ := aux_sym_6198 C C' (by omega)
  obtain ⟨aux_sym_1352, aux_sym_6682⟩ := aux_sym_6682 C C' (by omega)
  obtain ⟨aux_sym_5653, sc⟩ := sc C C' (by omega)
  obtain ⟨e₁, h₁⟩ : ∃ x, x = 1 + (C' + 2) + 1 := ⟨_, rfl⟩
  have h_step_45321 := aux_sym_4729.T.aux_sym_6738.aux_sym_3724 h₁.le
  refine ⟨(e₁ + cm + 1) * aux_sym_5702 + (e₁ * aux_sym_5653 + 1 + 1 + 1 + 1) * cm + ((1 + ((C' + 2) * 2 + 4)) * aux_sym_1352 + 0 + 1),
    fun D D' i q s τ q₁ κ hf E Z r R R' r1 ⟨r2, aux_sym_1252⟩ aux_sym_7269 aux_sym_5944 hr g hg => ?_⟩
  replace aux_sym_6198 := aux_sym_6198 D D' i q s τ q₁ κ hf
  replace aux_sym_9945 := aux_sym_9945 κ.D₁ (by have := κ.num.2.1; omega)
  obtain ⟨-, -, -, pp, h_step_16599, -, -, -, ⟨aux_sym_3759, -⟩, -⟩ := s.hy
  have q0 := κ.b.aux_sym_10091.2.1
  have M0 := κ.g.pos.2.1
  have aux_sym_5432 : 0 < E := let ⟨_, _, h, _⟩ := hg 0; (pow_pos pp.pos _).trans_le h
  have aux_sym_5670 : 2 ≤ q₁ + E := by omega
  obtain ⟨P, hP⟩ : ∃ x, x = i.p ^ Nat.log i.p E * i.p' ^ Nat.log i.p' E := ⟨_, rfl⟩
  have P0 : 0 < P := hP ▸ mul_pos (pow_pos pp.pos _) (pow_pos h_step_16599.pos _)
  have b₂ : q₁ ^ C' * P ≤ (q₁ + E) ^ (C' + 2) := by
    rw [pow_add, hP, sq]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.mul_le_mul ((Nat.pow_log_le_self _ aux_sym_5432.ne').trans (by omega))
      ((Nat.pow_log_le_self _ aux_sym_5432.ne').trans (by omega)))
  have b₁ : q₁ ≤ (q₁ + E) ^ 1 := by rw [pow_one]; omega
  have b₃ := h₁ ▸ aux_le_lem_4116 aux_sym_5670 b₁ b₂
  choose g₁ g1 g2 aux_sym_8244 using fun a : aux_sym_5566 κ.D₁.n => let ⟨x, y, hx, hy, h, d, e⟩ := hg (a⁻¹.1 * aux_sym_7081 ℚ κ.b.ι)
    aux_decl_212 κ aux_sym_2094 ex h (aux_lem_32512 d ((mul_dvd_mul (pow_dvd_pow _ (Nat.le_log_of_pow_le pp.one_lt hx))
      (pow_dvd_pow _ (Nat.le_log_of_pow_le h_step_16599.one_lt hy))).trans hP.symm.dvd) P0) e fun l h => ((Nat.Prime.dvd_mul l.2).1 (hP ▸ h)).elim
        (fun h => (l.2.dvd_of_dvd_pow h).mul_right _) fun h => (l.2.dvd_of_dvd_pow h).mul_left _
  obtain ⟨A, hA⟩ : ∃ A : aux_sym_5566 κ.D₁.n → aux_sym_5527 κ.D₁.n → aux_sym_5566 κ.D₁.n, ∀ a γ, A a γ = (g₁ a)⁻¹ * a * aux_sym_9587 γ := ⟨_, fun _ _ => rfl⟩
  have lv := fun γ (m : γ ∈ κ.g.Γ) => (((aux_sym_2094 κ.D₁).2.1 3 _ three_pos).2 dvd_rfl).1 ⟨γ, m.1, rfl⟩
  have aux_sym_4464 : ∀ a ∈ R', ∀ γ ∈ κ.g.Γ, A a γ ∈ Q κ.D₁ := fun a m γ k => hA a γ ▸ mul_mem (mul_mem (inv_mem (g1 a)) (r2 m).1) (lv γ k).1
  have Ab : ∀ a ∈ R', ∀ γ ∈ κ.g.Γ, ∀ l : aux_sym_7730, aux_sym_5701 (aux_sym_10744 l) ‖((P * κ.M : ℕ) : ℚ_[l])‖⁻¹ (aux_sym_8265 l (A a γ)) := fun a m γ k l => by
    rw [hA, map_mul, map_mul, map_inv, Nat.cast_mul, norm_mul, mul_inv, ← mul_one (_ * _ : ℝ)]
    exact aux_lem_9406 (aux_lem_9406 ⟨(aux_sym_8244 a l).1.2, (aux_sym_8244 a l).1.1⟩ (((aux_sym_2094 _).2.1 _ a M0).1.2 ((aux_sym_7617 _ _ _ _ κ.g).2.1 a (r2 m)) l) (by positivity)
      (by positivity)) ((aux_iff_lem_1094 (norm_nonneg _)).1 ((lv γ k).2 l)).2.1 (by positivity) one_pos.le
  have h_step_51573 : ∀ a ∈ R', ∀ γ ∈ κ.g.Γ, ∀ l : aux_sym_7730, ¬ l.1 ∣ i.p * i.p' → (aux_sym_8265 l a)⁻¹ * aux_sym_8265 l (A a γ) ∈ κ.g.K' l := fun a m γ k l o => by
    obtain ⟨x, x1, aux_sym_9368⟩ := (r2 m).2 l
    simpa [hA, mul_assoc] using mul_mem (mul_mem (mul_mem (inv_mem aux_sym_9368) (aux_sym_2842 κ.g l x1 (inv_mem ((aux_sym_8244 a l).2 o)))) aux_sym_9368)
      (show aux_sym_8265 l (aux_sym_9587 γ) ∈ _ from Subgroup.mem_iInf.1 k.2 l)
  have h_step_25320 : ∀ a ∈ R', ∀ γ ∈ κ.g.Γ, κ.aux_sym_1065 (q₁ ^ C' * P) (A a γ) := fun a m γ k => ⟨aux_sym_4464 a m γ k, by positivity, fun l => ⟨fun o =>
    aux_lem_804 (Ab a m γ k l) (by
      rw [Nat.cast_mul, Nat.cast_mul, norm_mul, norm_mul, mul_inv, mul_inv, mul_comm, aux_sym_2804 l M0, Nat.cast_pow, norm_pow, aux_sym_2804 l q0,
        inv_pow, inv_inv, inv_inv, ← pow_mul']
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (aux_decl_269 l).le (aux_le_lem_649 κ o)) (by positivity)), fun o =>
    let ⟨x, x1, aux_sym_9368⟩ := (r2 m).2 l; ⟨x, x1, by simpa [mul_assoc] using mul_mem aux_sym_9368 (h_step_51573 a m γ k l (τ.pl l o).1)⟩⟩⟩
  have aux_sym_9003 := one_mem κ.g.Γ
  have pa : ∀ a ∈ R', ∀ a' ∈ R', ∀ γ ∈ κ.g.Γ, aux_decl_381 κ.D₁ κ.x' (A a γ * (A a' 1)⁻¹) ≤ cm → κ.aux_sym_6463 (A a γ * (A a' 1)⁻¹).1 :=
    fun a m a' m' γ k h => aux_sym_6198 _ cm _ _ (h_step_25320 a m γ k) (h_step_25320 a' m' 1 aux_sym_9003) h (((aux_sym_32 (aux_le_lem_4116 aux_sym_5670 b₃ (aux_sym_1813 aux_sym_5670 cm)) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega))).trans_lt aux_sym_7269)
  have aux_sym_3582 : κ.x' ∈ κ.D₁.X := κ.b.aux_sym_10091.2.2.1.2.2.2.1 _ s.aux_sym_638.2.1.pt.1.1
  have hom := fun a (m : a ∈ Q κ.D₁) => (((aux_sym_2094 _).1 a m.1).2.1.1 m).2.2
  have aux_sym_10448 : ∀ (Y : ℕ) (x : ℝ), Y ≤ Z → Z * x < 1 → Y * x < 1 := fun Y x h k => (le_total 0 x).elim (fun p =>
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) p).trans_lt k) fun p => (mul_nonpos_of_nonneg_of_nonpos Y.cast_nonneg p).trans_lt one_pos
  have nb : ∀ a ∈ R', ∀ a' ∈ R', ∀ γ ∈ κ.g.Γ, Z * aux_sym_8639 _ (aux_sym_816 (A a 1)⁻¹.1 κ.x') (aux_sym_47 γ (aux_sym_816 (A a' 1)⁻¹.1 κ.x') - aux_sym_816 (A a 1)⁻¹.1 κ.x') < 1 →
      ∀ j ≤ c₁ + 1, aux_decl_381 κ.D₁ κ.x' ((A a γ * (A a' 1)⁻¹) ^ j) ≤ cm := fun a m a' m' γ k h =>
    (aux_sym_9945 _ aux_sym_3582 _ (hom _ (mul_mem (aux_sym_4464 a m γ k) (inv_mem (aux_sym_4464 a' m' 1 aux_sym_9003))))).1 (by
      have := (aux_sym_10448 1 _ ((Nat.one_le_pow _ _ (by omega)).trans aux_sym_5944) h).le
      rwa [← aux_eq_lem_9720 (aux_sym_4464 a m 1 aux_sym_9003).1, aux_eq_lem_9037, Nat.cast_one, one_mul, show aux_sym_816 _ (_ - _) = aux_sym_816 _ _ - aux_sym_816 _ _ from mulVec_sub _ _ _,
        aux_eq_lem_9037, ← aux_eq_lem_9582, ← aux_eq_lem_8987, ← aux_eq_lem_8987, ← Units.val_mul, ← Units.val_mul, show A a 1 * aux_sym_9587 γ = A a γ by simp [hA]] at this)
  obtain ⟨T, t1, t2, aux_sym_9222⟩ := aux_le_lem_1121 R' (fun a a' => ∃ γ ∈ κ.g.Γ, aux_decl_381 κ.D₁ κ.x' (A a γ * (A a' 1)⁻¹) ≤ cm) (fun a a' ⟨γ, k, h⟩ =>
    ⟨γ⁻¹, inv_mem k, by
      rwa [show A a' γ⁻¹ * (A a 1)⁻¹ = (A a γ * (A a' 1)⁻¹)⁻¹ by simp [hA, mul_assoc], aux_decl_381, inv_inv, mul_assoc (_ * _), trace_mul_comm,
        ← mul_assoc]⟩) (Δ := (2 * (P * κ.M * (P * κ.M)).divisors.card) ^ aux_sym_1352) fun a' m' T aux_sym_7674 h => by
    choose! γ h_step_37974 h_step_44019 using h
    refine Nat.cast_le.1 ((Set.encard_coe_eq_coe_finsetCard T).ge.trans ((aux_sym_6682 D D' i q s τ q₁ κ _ (by positivity)).trans'
      (Set.encard_le_encard_of_injOn
      (f := fun a => aux_sym_9701 (A a (γ a) * (A a' 1)⁻¹)⁻¹.1 * κ.b.J * i.e) (fun a m => ⟨_, mul_mem (aux_sym_4464 a (aux_sym_7674 m) _ (h_step_37974 a m))
        (inv_mem (aux_sym_4464 a' m' 1 aux_sym_9003)), ((aux_sym_2094 _).2.1 _ _ (by positivity)).1.1 fun l => ?_, pa a (aux_sym_7674 m) a' m' _ (h_step_37974 a m) (h_step_44019 a m), rfl⟩)
      fun a m b k e => aux_sym_1252 a (aux_sym_7674 m) b (aux_sym_7674 k) fun l hl => ?_)))
    · rw [map_mul, map_inv, Nat.cast_mul, norm_mul, mul_inv]
      exact aux_lem_9406 (Ab a (aux_sym_7674 m) _ (h_step_37974 a m) l) ⟨(Ab a' m' 1 aux_sym_9003 l).2, (Ab a' m' 1 aux_sym_9003 l).1⟩ (by positivity) (by positivity)
    have o : ¬ l.1 ∣ i.p * i.p' := fun o => l.2.ne_one (Nat.eq_one_of_dvd_coprimes κ.num.2.2.2.1 ((κ.g.pos.2.2.2 l).1 hl) o)
    refine ⟨aux_sym_8265 l (A b (γ b) * (A a (γ a))⁻¹), ((aux_sym_2094 _).1 _ (mul_mem (aux_sym_4464 b (aux_sym_7674 k) _ (h_step_37974 b k)) (inv_mem (aux_sym_4464 a (aux_sym_7674 m) _ (h_step_37974 a m)))).1).1 l,
      aux_eq_lem_13677 κ ?_ l, (κ.g.lo l).aux_sym_5807.1 (by
        simpa [mul_assoc] using mul_mem (h_step_51573 b (aux_sym_7674 k) _ (h_step_37974 b k) l o) (inv_mem (h_step_51573 a (aux_sym_7674 m) _ (h_step_37974 a m) l o)))⟩
    have := congrArg (aux_sym_9701 (A b (γ b) * (A a' 1)⁻¹).1 * ·) e
    simp only [← Matrix.mul_assoc, ← aux_eq_lem_11993, ← Units.val_mul, mul_inv_cancel, Units.val_one, aux_lem_13646, Matrix.one_mul] at this
    rwa [_root_.mul_inv_rev, inv_inv, ← mul_assoc, inv_mul_cancel_right] at this
  have eq : ∀ a ∈ T, ∀ a' ∈ T, ∀ γ ∈ κ.g.Γ, _ → a = a' := fun a m a' m' γ k h =>
    aux_sym_9222 a m a' m' ⟨γ, k, pow_one (A a γ * _) ▸ nb a (t1 m) a' (t1 m') γ k h 1 (by omega)⟩
  classical
  refine ⟨T.image fun a => aux_sym_816 (A a 1)⁻¹.1 κ.x', ?_, forall_mem_image.2 fun a m => ⟨(hom _ (inv_mem (aux_sym_4464 a (t1 m) 1 aux_sym_9003))).2 _ aux_sym_3582,
    forall_mem_image.2 fun a' m' γ k h => ?_⟩, forall_mem_image.2 fun a m => ⟨_, mem_image_of_mem _ (r1 (t1 m)), by
      rw [Matrix.mul_assoc, ← g2, ← Matrix.mul_assoc, aux_eq_lem_8987, ← Units.val_mul, hA]; simp [AuxNs6178.x']⟩⟩
  · rw [card_image_of_injOn fun a m a' m' e => eq a m a' m' 1 aux_sym_9003 (by
      rw [show aux_sym_816 (A a' 1)⁻¹.1 κ.x' = _ from e.symm]; simp [aux_sym_47, aux_sym_8639])]
    have aux_sym_8380 : 0 < i.N.divisors.card := card_pos.2 ⟨1, Nat.one_mem_divisors.2 aux_sym_3759.ne'⟩
    have u1 := Nat.le_mul_of_pos_right (q₁ + E) aux_sym_8380
    have aux_sym_8753 := aux_sym_5670.trans u1
    refine Nat.le_of_mul_le_mul_right (hr.trans (t2.trans (Nat.mul_le_mul_left _ ((aux_le_lem_4116 aux_sym_8753 (aux_sym_32 (a := 1 + ((C' + 2) * 2 + 4)) ?_ _)
      (pow_zero _).ge).trans (Nat.pow_le_pow_right (by omega) (by omega)))))) (by positivity)
    have aux_sym_3308 := mul_dvd_mul_left P (κ.num.2.2.2.2.trans (mul_dvd_mul_left _ (pow_dvd_pow_of_dvd
      (prod_mem_of_finset_lem_20 _ _ fun l m => (τ.pl l m).2.2.1) 2)))
    have := aux_lem_18931 i.N i.N
    rw [pow_add, pow_one, pow_add]
    refine Nat.mul_le_mul aux_sym_8753 ((card_le_card (Nat.divisors_subset_of_dvd (n := (q₁ ^ C' * P) ^ 2 * (i.N * i.N * (i.N * i.N)))
      (by positivity) ((mul_dvd_mul aux_sym_3308 aux_sym_3308).trans (dvd_of_eq (by ring))))).trans ((aux_lem_18931 _ _).trans (Nat.mul_le_mul
        ((Nat.card_divisors_le_self _).trans (aux_sym_32 (b₂.trans (Nat.pow_le_pow_left u1 _)) 2)) ((aux_lem_18931 _ _).trans
          ((Nat.mul_le_mul this this).trans (le_trans (le_of_eq (by ring))
            (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by omega)) 4)))))))
  obtain rfl := eq a m a' m' γ k h
  have aQ := aux_sym_4464 a (t1 m) 1 aux_sym_9003
  obtain ⟨v, v1, v2, v3, aux_sym_5719⟩ := (aux_sym_9945 (aux_sym_816 (A a 1)⁻¹.1 κ.x') ((hom _ (inv_mem aQ)).2 _ aux_sym_3582) _ (hom _ (lv γ k).1)).2 ((q₁ + q₁ ^ C' * P) ^ aux_sym_5653) ⟨γ, k.1, rfl⟩ (by
    rw [aux_eq_lem_9582]
    exact_mod_cast aux_sym_10448 _ _ (((aux_sym_32 (aux_le_lem_4116 aux_sym_5670 (aux_le_lem_4116 aux_sym_5670 (aux_sym_32 b₃ aux_sym_5653) ((Nat.le_of_dvd q0 (Int.natAbs_dvd_natAbs.2
      κ.b.aux_sym_10091.2.2.2.1)).trans b₁)) (aux_sym_5670.trans_eq (pow_one _).symm)) cm).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans aux_sym_5944) h)
  have ae := aux_sym_10576.aux_eq_lem_13733 (show aux_sym_10576 κ.D₁.L (A a 1).1 from aQ.1.1.1) (A a 1).mul_inv (aux_sym_7755 v)
  refine ⟨Units.ext (Matrix.map_injective (Int.cast_injective (α := ℚ)) ((congrArg Units.val (aux_sym_5719 (sc D D' i q s τ q₁ κ _ _ v _
    (h_step_25320 a (t1 m) 1 aux_sym_9003) rfl (v1.imp fun j e => by rw [ae, Units.conj_pow, e, mul_zero, zero_mul]) ?_ (by
      rw [← aux_eq_lem_9720 aQ.1, aux_eq_lem_9037] at v3
      rw [← eq_of_matrix_lem_481]; exact_mod_cast v3)))).trans (Matrix.map_one _ Int.cast_zero Int.cast_one).symm)), rfl⟩
  rw [ae]
  refine Submodule.span_induction (p := fun X _ => κ.aux_sym_6463 ((A a 1).1 * X * (A a 1)⁻¹.1)) ?_ (fun j _ b _ => by simp [aux_sym_9701])
    (fun X Y _ _ p p' j o b u => ?_) (fun z X _ p j o b u => ?_) v2
  · rintro _ ⟨j, hj, rfl⟩
    have e : A a (γ ^ j) = A a 1 * aux_sym_9587 γ ^ j := by simp [hA]
    have := pa a (t1 m) a (t1 m) _ (pow_mem k j) (by
      rw [e, ← conj_pow, show A a 1 * aux_sym_9587 γ = A a γ by simp [hA]]; exact nb a (t1 m) a (t1 m) γ k h j hj)
    rwa [e] at this
  · rw [mul_add, add_mul, show aux_sym_9701 (_ + _) = aux_sym_9701 _ + aux_sym_9701 _ from Matrix.map_add _ Rat.cast_add _ _, Matrix.mul_add, Matrix.add_mul,
      add_mulVec, p j o b u, p' j o b u, add_zero]
  · rw [mul_smul_comm, smul_mul_assoc, show aux_sym_9701 (z • _) = (z : ℂ) • aux_sym_9701 _ from ext fun _ _ => Rat.cast_mul _ _, Matrix.mul_smul,
      Matrix.smul_mul, smul_mulVec, p j o b u, smul_zero]
end aux_sym_6671.aux_sym_6929.AuxNs5903
