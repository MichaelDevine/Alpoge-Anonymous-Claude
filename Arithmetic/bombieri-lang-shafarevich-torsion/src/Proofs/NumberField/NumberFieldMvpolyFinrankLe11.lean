import Proofs.Galois.GaloisIntermediateFieldNumberField17
import Proofs.NumberField.NumberFieldMvpolyFinrank50

set_option autoImplicit false

open MvPolynomial Module aux_sym_4033.aux_sym_6445

namespace aux_sym_4033.aux_sym_7037
namespace aux_sym_8256

theorem aux_lem_451 (n d : ℕ) : (finsetDef_141 n d).card ≤ (d + 1) ^ n := by
  have h := Finset.card_le_card_of_injOn (s := finsetDef_141 n d) (t := Fintype.piFinset fun _ : Fin n => Finset.range (d + 1))
    (fun α => (α : Fin n → ℕ)) (fun α hα => by
      have h1 := (Finset.mem_finsuppAntidiag.1 (Finset.mem_coe.1 hα)).1
      refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le ?_))
      rw [← h1]
      exact Finset.single_le_sum (f := fun i => α i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    fun α _ β _ h => DFunLike.coe_injective h
  rwa [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ, Fintype.card_fin] at h

theorem aux_sym_8785 {n m : ℕ} {P : aux_sym_7951 n} (hP : P.IsHomogeneous m) {B : ℝ} (aux_sym_9577 : 0 ≤ B) (hB : ∀ α, ‖P.coeff α‖ ≤ B)
    {x : Fin n → ℂ} (hx : ∀ a, ‖x a‖ ≤ 1) : ‖eval x P‖ ≤ ((m + 1) ^ n : ℕ) * B := by
  rw [eval_eq']
  have h1 : ‖∑ α ∈ P.support, P.coeff α * ∏ i, x i ^ α i‖ ≤ ∑ _α ∈ P.support, B := by
    refine norm_sum_le_of_le _ fun α _ => ?_
    rw [norm_mul, norm_prod]
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hB α)
    refine (Finset.prod_induction _ (fun t : ℝ => 0 ≤ t ∧ t ≤ 1)
      (fun a b ha hb => ⟨mul_nonneg ha.1 hb.1, mul_le_one₀ ha.2 hb.1 hb.2⟩) ⟨zero_le_one, le_rfl⟩
      fun i _ => ⟨norm_nonneg _, ?_⟩).2
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hx i)
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_trans (Finset.card_le_card fun α hα => ?_) (aux_lem_451 n m))) aux_sym_9577)
  have : ∑ i, α i = m := by
    rw [← hP (mem_support_iff.1 hα), Finsupp.weight_apply, Finsupp.sum_fintype] <;> simp
  exact Finset.mem_finsuppAntidiag.2 ⟨this, Finset.subset_univ _⟩

theorem low (aux_sym_3428 : numberFieldIdealFinsetDef_2) {n d D : ℕ} (e : AuxNs5078 n d) {L : Type} [Field L] [CharZero L] {F : MvPolynomial (Fin n) L}
    (hom : F.IsHomogeneous d) (aux_sym_6371 : ∀ ψ, IsIntegral ℤ (val F ψ)) (aux_sym_1531 : 0 < D) {l : Fin e.s} {z : L} (aux_sym_2279 : IsIntegral ℤ z)
    (hz : (D : L) = val F (e.φ l) * z) (O : ValuationSubring L) : auxDef_11444 O D F := by
  rintro x aux_sym_8180 ⟨i, hi⟩
  have io : ∀ y : L, IsIntegral ℤ y → y ∈ O := fun y h =>
    (aux_sym_3428.1 L 1 y one_pos).2 ⟨0, by rwa [pow_zero, one_mul]⟩ O (by rw [Nat.cast_one, map_one])
  have q := congrArg (fun P => O.valuation (eval x P)) (e.cert L F hom l i)
  simp only [map_mul, map_pow, eval_C, eval_X, hi, one_pow, mul_one, map_sum] at q
  by_contra g
  have s := O.valuation.map_sum_lt (s := Finset.univ)
    (f := fun j => eval x (map (val F) (e.G l i j)) * eval x (pderiv j F))
    ((_root_.map_ne_zero O.valuation).2 (Nat.cast_ne_zero.2 aux_sym_1531.ne' : (D : L) ≠ 0)) fun j _ => by
      rw [map_mul]
      exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2
        (eval_mem (fun a _ => by rw [coeff_map]; exact io _ (aux_sym_6371 _)) aux_sym_8180))).trans_lt (not_le.1 fun a => g ⟨j, a⟩)
  rw [← q, hz, map_mul] at s
  exact s.not_ge (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (io z aux_sym_2279)))

theorem aux_decl_503 {n d r : ℕ} (d2 : 2 ≤ d) (e : AuxNs5078 n d) {P : aux_sym_7951 n} (hom : P.IsHomogeneous d) {B T : ℝ} (aux_sym_10729 : 1 ≤ B)
    (co : ∀ α, ‖P.coeff α‖ ≤ B) {l : Fin e.s}
    (h₂ : ∀ i j (x : Fin n → ℂ), (∀ a, ‖x a‖ ≤ 1) → ‖eval x (map (val P) (e.G l i j))‖ ≤ B)
    (hD : 1 ≤ ‖val P (e.φ l)‖ * B ^ r) (hT : (n + 1) * B ^ (r + 1) ≤ T) : auxDef_161 d T P := by
  have aux_sym_9577 : 0 ≤ B := zero_le_one.trans aux_sym_10729
  have h_step_2207 : B ^ (r + 1) ≤ (n + 1) * B ^ (r + 1) :=
    le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left n.cast_nonneg)
  have aux_sym_8380 : 0 ≤ T := le_trans (by positivity) hT
  refine ⟨fun α => (co α).trans ((le_self_pow₀ aux_sym_10729 r.succ_ne_zero).trans (h_step_2207.trans hT)),
    aux_sym_5438 (fun j => hom.pderiv) (by omega) aux_sym_8380 fun x i x1 aux_sym_6817 => ?_⟩
  have q := congrArg (eval x) (e.cert ℂ P hom l i)
  simp only [map_mul, map_pow, eval_C, eval_X, aux_sym_6817, one_pow, mul_one, map_sum] at q
  have s : ‖val P (e.φ l)‖ ≤ ∑ _j : Fin n, B * ‖fun j => eval x (pderiv j P)‖ := by
    rw [q]
    refine norm_sum_le_of_le _ fun j _ => (norm_mul_le _ _).trans (mul_le_mul (h₂ i j x x1) ?_ (norm_nonneg _) aux_sym_9577)
    exact norm_le_pi_norm (fun j => eval x (pderiv j P)) j
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
  refine hD.trans ((mul_le_mul_of_nonneg_right s (by positivity)).trans ?_)
  have t0 := mul_nonneg (pow_nonneg aux_sym_9577 (r + 1)) (norm_nonneg fun j => eval x (pderiv j P))
  rw [pow_succ] at t0 ⊢
  linarith

theorem aux_sym_216 (aux_sym_6682 : derivationMvpolyMatrixDef_4) (aux_sym_3428 : numberFieldIdealFinsetDef_2) {n d c : ℕ} (d2 : 2 ≤ d) (e : AuxNs5078 n d) (c0 : 1 ≤ c)
    (h : ∀ (P : aux_sym_7951 n) (M : ℝ), 1 ≤ M → (∀ α, ‖P.coeff α‖ ≤ M) → ∀ l, ‖val P (e.φ l)‖ ≤ c * M ^ c ∧
      ∀ i j (x : Fin n → ℂ), (∀ a, ‖x a‖ ≤ 1) → ‖eval x (map (val P) (e.G l i j))‖ ≤ c * M ^ c)
    {L : Type} [Field L] [NumberField L] (F : MvPolynomial (Fin n) L) {H M T : ℝ} (H1 : 1 ≤ H)
    (hM : M = H ^ ((finsetDef_141 n d).card * d + 1)) (hT : (n + 1) * (c * M ^ c) ^ (finrank ℚ L + 1) ≤ T)
    (hom : F.IsHomogeneous d) (aux_sym_10448 : mvpolyDef_82 F) (sz : ∀ α, AuxNs32 H (F.coeff α)) :
    ∃ b D : ℕ, 0 < b ∧ 0 < D ∧ (D : ℝ) ≤ T ∧ ∀ (L' : Type) [Field L'] [Algebra L L'],
      AuxNs5212 d D T (map (algebraMap L L') (C ((b : L) ^ d) * F)) := by
  obtain ⟨b, aux_sym_3389, aux_sym_8407, aux_sym_6691⟩ := den (by omega) hom fun α => (sz α).1
  have aux_sym_1090 : 1 ≤ M := hM ▸ one_le_pow₀ H1
  have aux_sym_7922 : M ≤ c * M ^ c := by simpa using mono aux_sym_1090 c0 c0
  have aux_sym_10729 := aux_sym_1090.trans aux_sym_7922
  have h_step_2207 : (c * M ^ c) ^ (finrank ℚ L + 1) ≤ (n + 1) * (c * M ^ c) ^ (finrank ℚ L + 1) :=
    le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left n.cast_nonneg)
  have u0 : (b : L) ^ d ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 aux_sym_3389.ne')
  have co : ∀ (ι : L →+* ℂ) α, ‖(map ι (C ((b : L) ^ d) * F)).coeff α‖ ≤ M := fun ι α => by
    rw [coeff_map, coeff_C_mul, map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast, hM, pow_succ,
      pow_mul]
    exact mul_le_mul (pow_le_pow_left₀ b.cast_nonneg aux_sym_8407 d) ((sz α).2 ι) (norm_nonneg _) (by positivity)
  have aux_sym_8008 : mvpolyDef_82 (C ((b : L) ^ d) * F) := fun k _ φ x a g => by
    have z := (_root_.map_ne_zero φ).2 u0
    simp only [pderiv_C_mul, eval₂_mul, eval₂_C, mul_eq_zero, z, false_or] at a g
    exact aux_sym_10448 k φ x a g
  have it : ∀ α, IsIntegral ℤ ((C ((b : L) ^ d) * F).coeff α) := fun α => by rw [coeff_C_mul]; exact aux_sym_6691 α
  have hom' := hom.C_mul ((b : L) ^ d)
  refine ⟨b, ?_⟩
  generalize C ((b : L) ^ d) * F = F' at co aux_sym_8008 it hom' ⊢
  obtain ⟨l, aux_sym_6643⟩ := e.ne L F' (Nat.cast_ne_zero.2 (by omega)) hom' aux_sym_8008
  have aux_sym_6371 : ∀ ψ, IsIntegral ℤ (val F' ψ) := fun ψ =>
    show eval₂ (Int.castRingHom L) (fun α => F'.coeff α) ψ ∈ integralClosure ℤ L from
      eval₂_mem (fun _ _ => intCast_mem _ _) it
  have aux_sym_10539 := fun (B : Type) [CommRing B] (ι : L →+* B) => ((aux_sym_6682 n L F').2.2.2.2.2.1 B ι).2.2.2.1
  have aux_sym_9191 : ∀ ι : L →+* ℂ, ‖ι (val F' (e.φ l))‖ ≤ c * M ^ c := fun ι => by
    rw [← aux_sym_10539 ℂ ι]
    exact (h _ M aux_sym_1090 (co ι) l).1
  obtain ⟨D, aux_sym_1531, ⟨z, aux_sym_2279, hz⟩, hD⟩ := aux_sym_2804 le_rfl (aux_sym_6371 _) aux_sym_6643 aux_sym_10729 aux_sym_9191
  refine ⟨D, aux_sym_3389, aux_sym_1531, ?_, fun L' _ _ => ⟨fun α => ?_, ?_, fun ι => ?_⟩⟩
  · obtain ⟨ι⟩ : Nonempty (L →+* ℂ) := inferInstance
    refine (hD ι).trans (le_trans ?_ (h_step_2207.trans hT))
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right (aux_sym_9191 ι) (by positivity)
  · rw [coeff_map]
    exact map_isIntegral_int _ (it α)
  · haveI : CharZero L' := charZero_of_injective_algebraMap (algebraMap L L').injective
    refine low aux_sym_3428 e (hom'.map _) (fun ψ => ?_) aux_sym_1531 (l := l) (map_isIntegral_int (algebraMap L L') aux_sym_2279) ?_
    · rw [aux_sym_10539]
      exact map_isIntegral_int _ (aux_sym_6371 ψ)
    · rw [aux_sym_10539, ← map_mul, ← hz, map_natCast]
  · rw [map_map]
    refine aux_decl_503 d2 e (hom'.map _) aux_sym_10729 (fun α => (co _ α).trans aux_sym_7922) (l := l) (h _ M aux_sym_1090 (co _) l).2 ?_ hT
    rw [aux_sym_10539]
    exact ((Nat.one_le_cast (α := ℝ)).2 aux_sym_1531).trans (hD _)

theorem top (aux_sym_3452 : auxDef_12900) {n s c m k r : ℕ} {H : ℝ} (hr : 1 ≤ r) (H1 : 1 ≤ H) (hn : n ≤ s) (hk : k ≤ m) :
    (n + 1) * (c * (H ^ k) ^ c) ^ (r + 1) ≤ aux_sym_2926 (s + 1 + (c + m * c + 1 + 1 + (c + m * c + 1) + 1) + 1) r H := by
  have H0 : 0 ≤ H := zero_le_one.trans H1
  have aux_sym_3389 : ∀ a, 0 ≤ aux_sym_2926 a r H := fun a => H0.trans (aux_sym_3452 a 0 r 0 0 H H hr H1).1
  have a1 : (H ^ k) ^ c ≤ aux_sym_2926 (m * c) r H := by
    have := (aux_sym_3452 0 0 r 0 (m * c) H H hr H1).2.2.2.2.1
    rw [zero_add] at this
    refine le_trans ?_ this
    rw [← pow_mul]
    exact (pow_le_pow_right₀ H1 (Nat.mul_le_mul_right c hk)).trans (pow_le_pow_left₀ H0 (aux_sym_3452 0 0 r 0 0 H H hr H1).1 _)
  have a2 : c * (H ^ k) ^ c ≤ aux_sym_2926 (c + m * c + 1) r H :=
    (mul_le_mul (aux_sym_3452 0 0 r 0 c H H hr H1).2.1 a1 (by positivity) (aux_sym_3389 _)).trans (aux_sym_3452 c (m * c) r 0 0 H H hr H1).2.2.2.1
  generalize c + m * c + 1 = A at a2 ⊢
  have a3 : (c * (H ^ k) ^ c) ^ (r + 1) ≤ aux_sym_2926 (A + 1 + A + 1) r H := by
    refine (pow_le_pow_left₀ (by positivity) a2 _).trans ?_
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right (aux_sym_3452 A 0 r 0 0 H H hr H1).2.2.2.2.2.1 (aux_sym_3389 _)).trans
      (aux_sym_3452 (A + 1) A r 0 0 H H hr H1).2.2.2.1
  have aux_sym_6438 : (n : ℝ) + 1 ≤ aux_sym_2926 (s + 1) r H :=
    le_trans (by exact_mod_cast Nat.succ_le_succ hn) (aux_sym_3452 0 0 r 0 (s + 1) H H hr H1).2.1
  exact (mul_le_mul aux_sym_6438 a3 (by positivity) (aux_sym_3389 _)).trans (aux_sym_3452 (s + 1) (A + 1 + A + 1) r 0 0 H H hr H1).2.2.2.1

end aux_sym_8256

open aux_sym_8256 in
theorem aux_lem_31559 : computableDef_20 → auxDef_12900 → normCoeffDef → derivationMvpolyMatrixDef_4 → numberFieldIdealFinsetDef_2 → numberFieldMvpolyFinrankDef_51 := by
  rintro aux_sym_6199 aux_sym_3452 ⟨a, ha, el⟩ aux_sym_6682 aux_sym_3428
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ :=
    fun {f g} hf hg => ((aux_sym_6199 f g).2 hf hg).1
  have mu : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ * g σ :=
    fun {f g} hf hg => ((aux_sym_6199 f g).2 hf hg).2.1
  have aux_sym_9569 : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ ^ g σ :=
    fun {f g} hf hg => ((aux_sym_6199 f g).2 hf hg).2.2.1
  have one : Computable fun _ : ℕ => (1 : ℕ) := Computable.const 1
  have aux_sym_1967 : Computable fun σ : ℕ => σ := Computable.id
  have hc : Computable fun σ => (a σ + 1) ^ σ * a σ := mu (aux_sym_9569 (ad ha one) aux_sym_1967) ha
  have hm : Computable fun σ : ℕ => (σ + 1) ^ σ * σ + 1 := ad (mu (aux_sym_9569 (ad aux_sym_1967 one) aux_sym_1967) aux_sym_1967) one
  have hA := ad (ad hc (mu hm hc)) one
  refine ⟨_, ad (ad (ad aux_sym_1967 one) (ad (ad (ad hA one) hA) one)) one, fun σ n hn d hd d2 L _ _ F H H1 hom aux_sym_10448 sz => ?_⟩
  obtain ⟨e, aux_sym_2971, aux_sym_2809, aux_sym_8600, aux_sym_8738⟩ := el σ n hn d hd d2
  have p1 : 1 ≤ (a σ + 1) ^ σ := Nat.one_le_pow _ _ (by omega)
  have ac : a σ ≤ (a σ + 1) ^ σ * a σ := Nat.le_mul_of_pos_left _ p1
  have hk : (finsetDef_141 n d).card * d + 1 ≤ (σ + 1) ^ σ * σ + 1 := Nat.succ_le_succ (Nat.mul_le_mul ((aux_lem_451 n d).trans
    ((Nat.pow_le_pow_left (Nat.succ_le_succ hd) n).trans (Nat.pow_le_pow_right (by omega) hn))) hd)
  refine aux_sym_216 aux_sym_6682 aux_sym_3428 d2 e (c := (a σ + 1) ^ σ * a σ) (by omega) (fun P M aux_sym_1090 co l => ⟨?_, fun i j x hx => ?_⟩) F H1 rfl
    (top aux_sym_3452 finrank_pos H1 hn hk) hom aux_sym_10448 sz
  · exact (aux_sym_8738 P M aux_sym_1090 co l).1.trans (mono aux_sym_1090 ac ac)
  · refine (aux_sym_8785 ((aux_sym_8600 l i j).map (val P)) (B := a σ * M ^ a σ) (by positivity) (fun β => ?_) hx).trans ?_
    · rw [coeff_map]
      exact (aux_sym_8738 P M aux_sym_1090 co l).2 i j β
    · rw [← mul_assoc, ← Nat.cast_mul]
      exact mono aux_sym_1090 (Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (by omega) n).trans
        (Nat.pow_le_pow_right (by omega) hn))) ac

end aux_sym_4033.aux_sym_7037
