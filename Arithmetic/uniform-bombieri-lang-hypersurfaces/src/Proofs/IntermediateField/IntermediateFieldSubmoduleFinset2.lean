import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly119
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyLt
set_option autoImplicit false
noncomputable section
namespace AuxNs2186.AuxNs2661.C
open IntermediateField Set
open aux_sym_9017 (AuxStruct153 aux_sym_6738 aux_sym_1905 aux_sym_10287 AuxNs2909 ht aux_le_lem_338 aux_le_lem_7029 aux_lt_lem_574)
open AuxNs2186.C (aux_sym_6930 aux_sym_929 aux_sym_4713 aux_sym_9404)
open AuxNs5267.aux_sym_2504.J (aux_sym_7980)
open Fintype (card)
open scoped Classical

theorem aux_lem_18 (aux_sym_10991 : AuxNs2186.C.auxDef_3777) (aux_sym_1166 : AuxNs2186.C.finsetDef_356) (ext : AuxNs2186.C.auxDef_10730) (aux_sym_7063 : AuxNs2186.C.AuxNs3713) (aux_sym_10921 : AuxNs2186.C.auxDef_8799) (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_9242 : aux_sym_9017.auxDef_14280) (aux_sym_1466 : aux_sym_9017.ringHomAlgHomProdDef) (aux_sym_9394 : aux_sym_9017.cardDef_144) : AuxNs2186.C.cardDef := by
  intro d B hp k K _ _ _ _ fg σ _ _ z D aux_sym_4243 _ Θ b w aux_sym_6643 aux_sym_8277 cs h_step_43669 kl tb
  obtain ⟨μ, aux_sym_3731, μ1, μ2, h_step_31155⟩ : ∃ μ : ValuationSubring K → ℕ, (∀ O, (∀ o, b o ∈ O) → 0 < μ O ∧ μ O ≤ w) ∧ (∀ O, ¬ (∀ o, b o ∈ O) → μ O = 0) ∧
      (∀ O, (∀ o, b o ∈ O) → aux_sym_6738 D O 1 Θ 1 → μ O = 1) ∧ ∀ O, (∀ o, b o ∈ O) → ¬ aux_sym_6738 D O 1 Θ 1 → μ O = w :=
    ⟨fun O => if ∀ o, b o ∈ O then if aux_sym_6738 D O 1 Θ 1 then 1 else w else 0, fun O q => by simp only [if_pos q]; split_ifs <;> omega, fun O q => if_neg q,
      fun O q q' => (if_pos q).trans (if_pos q'), fun O q q' => (if_pos q).trans (if_neg q')⟩
  have aux_sym_4494 : aux_sym_929 k μ := ⟨insert Θ (Finset.univ.image b ∪ Finset.univ.image z), fun O _ h => μ2 O (fun o => h _ (by simp)) ⟨z, fun i => h _ (by simp), by
    rw [aux_lem_4930 aux_sym_4243, map_one, one_pow, one_mul]
    exact (O.valuation_le_one_iff _).2 (h _ (by simp))⟩⟩
  have gb : ∀ o, b o * Θ ^ w ∈ aux_sym_6930 D μ w := fun o => (((aux_sym_10921 k K fg σ z D aux_sym_4243).1 μ w).1 _).2 fun O aux_sym_8177 π un => by
    by_cases q : ∀ o, b o ∈ O
    · by_cases q' : aux_sym_6738 D O 1 Θ 1
      · have := (q'.pow w).smul (g' := b o) (γ' := 1) (by rw [one_pow, mul_one]; exact (O.valuation_le_one_iff _).2 (q o))
        rw [mul_one] at this
        exact aux_lem_22532 un (r := 0) (by rwa [pow_zero, mul_one]) (Nat.zero_le _)
      · rw [h_step_31155 O q q']
        exact kl o O aux_sym_8177 π un
    · rw [μ1 O q, ceilDiv_zero]
      exact aux_lem_22532 un (kl o O aux_sym_8177 π un) (Nat.sub_le _ _)
  obtain ⟨i₀⟩ : Nonempty σ := Fintype.card_pos_iff.1 (by omega)
  have aux_sym_3389 : b none ≠ 0 := (div_ne_zero_iff.1 (tb.1.ne_zero i₀)).2
  choose T T1 aux_sym_1183 using ring_hom_alg_hom_eq_lem_30 σ aux_sym_1466 fg
  obtain ⟨O, u, i, A, m, t₀, m0, h_step_20022, nb, aux_sym_9778, hμ, h_step_3795, aux_sym_3879⟩ := aux_sym_10991 k K fg σ z D aux_sym_4243 (Option σ) b μ w w (card σ + 1) T aux_sym_4494 (fun O => by
      by_cases q : ∀ o, b o ∈ O
      · rw [if_pos q]; exact aux_sym_3731 O q
      · rw [if_neg q]; exact μ1 O q) ⟨aux_sym_6643, _, b none * Θ ^ w, tb, mul_ne_zero aux_sym_3389 (pow_ne_zero _ h_step_43669), by
      rintro _ (rfl | ⟨i, rfl⟩)
      · rw [mul_one]; exact gb none
      · rw [mul_right_comm, mul_div_cancel₀ _ aux_sym_3389]; exact gb (some i)⟩ (by_contra fun q => tb.1.transcendental i₀ (mem_algebraicClosure_iff.1 (div_mem
        (mem_algebraicClosure_iff.2 (not_not.1 fun x => q ⟨some i₀, x⟩)) (mem_algebraicClosure_iff.2 (not_not.1 fun x => q ⟨none, x⟩))))) T1
  have ⟨aux_sym_3308, un, ⟨aux_sym_9707, E, aux_sym_9634, _⟩, aux_sym_10271, _⟩ := nb
  obtain ⟨aux_sym_9461, ch⟩ := aux_sym_7737 aux_sym_7649 aux_sym_4243 aux_sym_9634
  obtain ⟨aux_sym_8177, aux_sym_8300, -, -, -, q⟩ := aux_sym_1466 k K fg σ O u i aux_sym_3308
  obtain ⟨S, _, _, φ, sj, lo, aux_sym_2745, top⟩ := aux_sym_1183 O u i aux_sym_3308
  obtain ⟨aux_sym_5059, aux_sym_569⟩ := q S φ (fun j => φ ⟨u j, aux_sym_8300 j⟩) sj lo aux_sym_2745 fun j => ⟨aux_sym_8300 j, rfl⟩
  obtain ⟨Δ, h_step_21083, -⟩ := (aux_sym_7649 k S aux_sym_5059 _ _ aux_sym_569).1
  obtain ⟨t, gt, v1⟩ : ∃ t, aux_sym_1905 E μ m (fun U => (ht (Subtype.val : A → K) U)⁻¹ ^ (card σ + 1)) t ∧ O.valuation (u i ^ m * t) = 1 :=
    ⟨t₀ / aux_sym_7980 D u ^ m, fun U d π p => by rw [div_mul_eq_mul_div]; exact (ch U _ _ _).1 (h_step_3795 U d π p), by
      rw [← mul_div_assoc, mul_comm, map_div₀, aux_sym_3879, map_pow, div_self (pow_pos (aux_lt_lem_1207 aux_sym_9461) m).ne']⟩
  have aux_sym_7635 : ∀ U, (ht (Subtype.val : A → K) U)⁻¹ ≤ 1 := fun U => inv_le_one_of_one_le₀ (aux_le_lem_338 _ U)
  have ga : ∀ o : Option A, aux_sym_1905 E μ m (fun U => (ht (Subtype.val : A → K) U)⁻¹) (o.elim 1 Subtype.val * t) := fun o U d π p => by
    rw [mul_assoc]
    refine (gt U d π p).smul ((mul_le_mul' (show _ ≤ ht (Subtype.val : A → K) U from ?_) (pow_le_pow_right_of_le_one' (aux_sym_7635 U) (show 2 ≤ card σ + 1 by omega))).trans_eq ?_)
    · cases o with
      | none => exact (map_one U.valuation).trans_le (aux_le_lem_338 _ U)
      | some a => exact aux_le_lem_7029 (Subtype.val : A → K) U a
    · rw [pow_two, mul_inv_cancel_left₀ (aux_lt_lem_574 _ U).ne']
  choose r1 r2 aux_sym_1252 using fun o => aux_sym_1166 k K S σ _ O φ u i E (Equiv.refl _) _ Δ sj lo aux_sym_2745 aux_sym_9634 aux_sym_3308 un (fun j => ⟨aux_sym_8300 j, rfl⟩) h_step_21083 A μ _ m m0 nb aux_sym_4494 hμ (ga o)
  obtain ⟨ν, h_step_5294, aux_sym_5277, h_step_53381⟩ : ∃ ν : ValuationSubring K → ℕ, ν O = 0 ∧ (∀ U, μ U = 1 → ν U = 1) ∧ ∀ U ≠ O, μ U ≠ 1 → ν U = m + 1 :=
    ⟨fun U => if μ U = 1 then 1 else if U = O then 0 else m + 1, (if_neg (by omega)).trans (if_pos rfl), fun U q => if_pos q, fun U q q' => (if_neg q').trans (if_neg q)⟩
  have h_step_29334 : ∀ U ≠ O, 0 < ν U := fun U q => (em (μ U = 1)).elim (fun x => (aux_sym_5277 U x).ge) fun x => (h_step_53381 U q x).symm ▸ m.succ_pos
  have rr := fun m g => (((aux_sym_10921 k K fg σ u E aux_sym_9634).1 ν m).1 g)
  obtain ⟨c1, c2, aux_sym_10146, -⟩ := aux_sym_1897 m0
  obtain ⟨aux_sym_10046, -, aux_sym_4544, -⟩ := aux_sym_1897 m.succ_pos
  have aux_sym_10007 : ∀ o : Option A, aux_sym_1905 E ν m (fun _ => 1) (o.elim 1 Subtype.val * t) := fun o U d π p => by
    have := (ga o U d π p).mono (aux_sym_7635 U)
    by_cases x : μ U = 1
    · rwa [aux_sym_5277 U x, ← x]
    · rcases eq_or_ne U O with rfl | y
      · rwa [h_step_5294, ← h_step_20022]
      · rw [h_step_53381 U y x, c2, ← aux_sym_10146]
        exact (r1 o U y d).1 π p
  have g1 : aux_sym_1905 E ν (m + 1) (fun _ => 1) (t * (u i)⁻¹) := fun U d π p => by
    rcases eq_or_ne U O with rfl | y
    · refine ⟨u, aux_sym_8300, ?_⟩
      rw [h_step_5294, ceilDiv_zero, Nat.sub_zero, aux_lem_4930 aux_sym_9634, map_one, one_pow, mul_one, map_mul, map_pow]
      refine (mul_le_mul' le_rfl (pow_le_pow_left' (un.2.2 π p.2.1) _)).trans_eq (Eq.trans ?_ v1)
      rw [← map_pow, ← map_mul, pow_succ', mul_assoc, inv_mul_cancel_left₀ un.1, mul_comm]
    have l : m - m ⌈/⌉ μ U ≤ m + 1 - (m + 1) ⌈/⌉ ν U ∧ m - m ⌈/⌉ ν U ≤ m + 1 - (m + 1) ⌈/⌉ ν U := by
      by_cases x : μ U = 1
      · rw [aux_sym_5277 U x, x, c1, Nat.sub_self]
        exact ⟨Nat.zero_le _, Nat.zero_le _⟩
      · rw [h_step_53381 U y x, aux_sym_4544]
        exact ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩
    by_cases x : ∀ a ∈ A, a ∈ U
    · have := (aux_sym_10007 none U d π p).mul ((r1 none U y d).2 x)
      rw [mul_one, mul_right_comm, Option.elim_none, one_mul] at this
      exact aux_lem_22532 p this l.2
    · exact aux_lem_22532 p (aux_sym_3818 aux_sym_7649 aux_sym_9242 aux_sym_1466 aux_sym_9634 aux_sym_9707 i d p x (gt U d π p)) l.1
  obtain ⟨β, eβ⟩ : ∃ β : Option A → S, ∀ o, β o = φ ⟨_, r2 o⟩ := ⟨_, fun _ => rfl⟩
  have h_step_31829 : β none ≠ 0 := (eβ none).trans_ne ((iff_of_ring_hom_lem_33 lo _).2 ((congrArg (fun x => O.valuation (u i ^ m * x)) (one_mul t)).trans v1))
  have h_step_39726 : ∀ o, β o ∈ aux_sym_4713 φ (u i) E ν m := fun o => ⟨_, ⟨_, (rr _ _).2 (aux_sym_10007 o), rfl⟩, (eβ o).symm⟩
  have h_step_6302 : β none ∈ aux_sym_4713 φ (u i) E ν (m + 1) := ⟨_, ⟨_, (rr _ _).2 g1, by
    have := un.1
    change u i ^ (m + 1) * (t * (u i)⁻¹) = u i ^ m * (1 * t)
    field_simp
    ring⟩, (eβ none).symm⟩
  have h_step_31205 : ∀ o, aux_sym_9017.derivationDef_50 Δ m (β o) := fun o => (eβ o).symm ▸ aux_sym_1252 o
  have gen : ∀ X : Set S, range β ⊆ X → adjoin k {a | ∃ g ∈ X, ∃ g' ∈ X, a = g / g'} = ⊤ := fun X h => top_le_iff.1 (top.ge.trans (adjoin.mono _ _ _ (by
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨_, h ⟨some ⟨a, aux_sym_9778 ha⟩, rfl⟩, _, h ⟨none, rfl⟩, eq_div_of_mul_eq h_step_31829 ?_⟩
    rw [eβ, eβ, ← map_mul]
    exact congrArg φ (Subtype.ext (show a.1 * (u i ^ m * (1 * t)) = u i ^ m * (a.1 * t) by ring)))))
  obtain ⟨aux_sym_5336, aux_sym_5555, -⟩ := aux_sym_10921 k S aux_sym_5059 _ _ Δ h_step_21083
  obtain ⟨f1, f2⟩ := aux_sym_5555 _ β m m0
  obtain ⟨n, aux_sym_6050, n0, y, g, ty, aux_sym_6713, hg⟩ := hp k S aux_sym_5059 _ _ Δ h_step_21083 (aux_sym_9404 Δ m β) m aux_sym_8277 False.elim (aux_sym_8299 cs i) (fun U => Nat.one_pos.trans_le (le_max_left 1 _)) f1
    ((aux_sym_5336 _ m).2.2.2 m0 ((Submodule.ne_bot_iff _).2 ⟨_, f2 h_step_31205 none, h_step_31829⟩)
      ⟨fun a => isAlgebraic_algebraMap (⟨a, (gen (aux_sym_6930 Δ (aux_sym_9404 Δ m β) m) (range_subset_iff.2 (f2 h_step_31205))).ge mem_top⟩ : adjoin k _)⟩)
  obtain ⟨c, c0, a, hc⟩ := ext k K S σ _ O φ u i E (Equiv.refl _) _ Δ sj lo aux_sym_2745 aux_sym_9634 aux_sym_3308 un (fun j => ⟨aux_sym_8300 j, rfl⟩) h_step_21083 ν _ _ β (fun o : Option {j // j ≠ i} => g * o.elim 1 y) m m0 n n0 aux_sym_8277 h_step_5294
    (fun e => h_step_31829 (congrFun e none)) (fun o => ⟨h_step_39726 o, h_step_31205 o⟩) (gen _ subset_rfl) ⟨_, h_step_31829, h_step_6302⟩ fun o => hg _ (by
      cases o with
      | none => exact .inl rfl
      | some j => exact .inr ⟨j, rfl⟩)
  obtain ⟨h, h0, hh⟩ := aux_sym_7063 k K S σ _ O φ u i E (Equiv.refl _) _ Δ sj lo aux_sym_2745 aux_sym_9634 aux_sym_3308 un (fun j => ⟨aux_sym_8300 j, rfl⟩) h_step_21083 ν y g c a m n n0 aux_sym_8277 h_step_5294 h_step_29334 ty aux_sym_6713 c0
    (fun j l => ⟨_, h_step_31829, (Nat.le_one_iff_eq_zero_or_eq_one.1 l).elim (fun e => e ▸ h_step_39726 none) fun e => e ▸ h_step_6302⟩) fun J p q => hc J _ (aux_sym_1111 g y J p q)
  rw [aux_sym_8299 cs i] at hh
  obtain ⟨N, aux_sym_2971⟩ : ∃ N, (d + 3) * n + 1 = N := ⟨_, rfl⟩
  rw [aux_sym_2971] at hh
  have aux_sym_3759 : 0 < N := aux_sym_2971 ▸ Nat.succ_pos _
  have : ∀ j, ∃ (G : K) (x : O), aux_sym_1905 E ν N (fun _ => 1) G ∧ u i ^ N * G = x ∧ φ x = h * if q : j = i then 1 else y ⟨j, q⟩ := fun j => by
    obtain ⟨x, ⟨G, a1, a2⟩, a3⟩ := hh (if q : j = i then 1 else y ⟨j, q⟩) (by
      split_ifs with q
      exacts [.inl rfl, .inr ⟨_, rfl⟩])
    exact ⟨G, x, (rr _ _).1 a1, a2, a3⟩
  choose G x aux_sym_10825 G2 aux_sym_8878 using this
  have x1 : φ (x i) = h := by rw [aux_sym_8878, dif_pos rfl, mul_one]
  have aux_sym_9368 := (iff_of_ring_hom_lem_33 lo _).1 (x1.trans_ne h0)
  have aux_sym_517 : (u i * (Θ / aux_sym_7980 D u)) ^ N ≠ 0 := pow_ne_zero _ (mul_ne_zero un.1 (div_ne_zero h_step_43669 aux_sym_9461))
  have fa : ∀ j U, aux_sym_10287 k U → ∀ π, AuxNs2909 U π → aux_sym_6738 D U N (x j / (u i * (Θ / aux_sym_7980 D u)) ^ N * Θ ^ N * π ^ (N - N ⌈/⌉ ν U)) 1 := fun j U d π p => (ch U _ _ _).2 (by
    convert aux_sym_10825 j U d π p using 1
    have := un.1
    rw [← G2, mul_pow, div_pow]
    field_simp)
  refine ⟨N, aux_sym_3759, by rw [← aux_sym_2971]; nlinarith, fun j => x j / (u i * (Θ / aux_sym_7980 D u)) ^ N, of_ring_hom_alg_hom_lem_40 aux_sym_4243.tb lo aux_sym_2745 (i := i) ?_ ty.1 fun j => ?_, fun U d j l => ⟨fun π p => ?_, fun q => ?_⟩⟩
  · obtain ⟨o, q⟩ := not_forall.1 fun q => (aux_sym_3731 O q).1.ne' h_step_20022
    have := ((aux_sym_9394 k K fg σ u E aux_sym_9634 O aux_sym_8177).2.1 u i _ _ _ aux_sym_3308 un).1 ((ch O _ _ _).1 (aux_decl_305 un ((aux_sym_1897 aux_sym_6643).2.2.2 w aux_sym_6643) (kl o O aux_sym_8177 _ un) (not_le.1 ((O.valuation_le_one_iff _).not.2 q)).le))
    rw [aux_lem_4930 aux_sym_9634, map_one, pow_one, pow_one, mul_one] at this
    rw [map_div₀, aux_sym_9368, one_lt_div₀ (aux_lt_lem_1207 aux_sym_517), map_pow, map_mul]
    exact pow_lt_one₀ zero_le ((mul_le_of_le_one_right' this).trans_lt un.2.1) aux_sym_3759.ne'
  · have n1 : (x i : K) ≠ 0 := fun e => by simp [e] at aux_sym_9368
    have e : x j / (u i * (Θ / aux_sym_7980 D u)) ^ N / (x i / (u i * (Θ / aux_sym_7980 D u)) ^ N) = x j / x i := div_div_div_cancel_right₀ aux_sym_517 _ _
    have q : (x j / x i : K) ∈ O := (O.valuation_le_one_iff _).1 (by rw [map_div₀, aux_sym_9368, div_one]; exact O.valuation_le_one _)
    refine ⟨e.symm ▸ q, mul_left_cancel₀ h0 ?_⟩
    have := aux_sym_8878 j
    rw [dif_neg j.2] at this
    rw [← this, ← x1, ← map_mul]
    exact congrArg φ (Subtype.ext ((congrArg (x i * · : K → K) e).trans (mul_div_cancel₀ _ n1)))
  · exact aux_lem_22532 p (fa j U d π p) (by rw [Pi.zero_apply, ceilDiv_zero]; exact Nat.sub_le _ _)
  · obtain ⟨π, p⟩ := aux_sym_4795 d.1
    have := fa j U d π p
    rwa [aux_sym_5277 U (μ2 U q (aux_decl_305 p ((aux_sym_1897 aux_sym_3759).2.2.2 _ (h_step_29334 U fun e => (aux_sym_3731 U q).1.ne' (e ▸ h_step_20022))) this l)), (aux_sym_1897 aux_sym_3759).1, Nat.sub_self, pow_zero, mul_one] at this
end AuxNs2186.AuxNs2661.C
