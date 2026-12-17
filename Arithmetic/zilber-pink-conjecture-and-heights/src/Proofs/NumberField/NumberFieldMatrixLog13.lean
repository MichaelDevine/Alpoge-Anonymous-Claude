import Proofs.NumberField.NumberFieldMatrixLogLe6
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly157

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open aux_sym_4729.X
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929.AuxNs2578
open Matrix NumberField Finset
open W (aux_sym_816 aux_sym_8415)
open aux_sym_2639 (auxDef_150)
variable {D D' : AuxStruct54} {i : AuxStruct101 D D'} {c q c₁ C C' q₁ : ℕ} {s : AuxNs2662 i c q} {τ : aux_sym_5232 s}
set_option maxHeartbeats 800000 in
def aux_sym_2926 {X : Prop} {α : Type} {P : α → Prop} (_ : X → ∃ a, P a) := P
def aux_decl_819 {X : Prop} {α β : Type} {γ : β → Type} {P : α → ∀ b, γ b → Prop} (_ : X → ∃ a b c, P a b c) := P
def auxDef_13576 [aux_sym_4729.T.Sc] [aux_sym_4729.T.AuxNs302 AuxStruct54] (S : aux_sym_10109) : Prop := ∀ D D' : AuxStruct54, aux_sym_10278.AuxNs363 D → aux_sym_4729.T.aux_sym_2678 ((aux_sym_4729.T.aux_sym_10453 D).aux_decl_400 (aux_sym_4729.T.aux_sym_10453 D')) (aux_sym_4729.T.aux_sym_326 8) aux_sym_4729.T.aux_sym_10453 fun c₁ : ℕ =>
  ∀ aux_sym_4323 r z, aux_decl_819 (fun h : aux_sym_10278.complexLogFinsetDef_2 S ∧ aux_sym_10278.AuxNs363 D => h.1 D h.2 c₁) aux_sym_4323 r z → aux_sym_4729.T.aux_sym_2678 ((aux_sym_4729.T.aux_sym_10453 D).aux_decl_400 (aux_sym_4729.T.aux_sym_10453 D')) (aux_sym_4729.T.aux_sym_326 8) aux_sym_4729.T.aux_sym_10453 fun n : ℕ =>
    ∀ j : ℕ, aux_sym_4729.T.aux_sym_2678 ((((aux_sym_4729.T.aux_sym_10453 D).aux_decl_400 (aux_sym_4729.T.aux_sym_10453 D')).aux_decl_400 (aux_sym_4729.T.aux_sym_10453 aux_sym_4323)).aux_decl_400 (aux_sym_4729.T.aux_sym_10453 j)) (aux_sym_4729.T.aux_sym_326 8) aux_sym_4729.T.aux_sym_10453
      (aux_sym_2926 fun h : aux_sym_2926 (fun h : aux_sym_2639.auxDef_11668 ∧ aux_sym_10278.AuxNs363 D => h.1 D D' h.2) n => h j)
theorem aux_lem_29052 [aux_sym_4729.T.Sc] [aux_sym_4729.T.AuxNs302 AuxStruct54] [aux_sym_1382] : ∀ S, T.aux_sym_10523 → T.auxDef_773 → T.finrankDef_49 → auxDef_7153 → T.complexProdDef_20 → logFinsetCardDef_14 → T.comapDef_14 → T.subgroupZmodFinsetDef → T.auxDef_11956 → T.cardDef_110 → auxDef_13576 S := by
  intro S aux_sym_6786 h_step_27635 aux_sym_2970 aux_sym_7617 aux_sym_1361 set aux_sym_4759 aux_sym_10715 aux_sym_1704 aux_sym_6357 D D' cr
  have h_step_31792 : W.auxDef_194 D := let ⟨_, _, _, _, _, _, _, _, h⟩ := cr; h.cut.aux_sym_10990.1
  obtain ⟨a₁, aux_sym_6786⟩ := aux_sym_6786 D D' h_step_31792
  obtain ⟨a₂, h_step_27635⟩ := h_step_27635 D D'
  obtain ⟨a₃, aux_sym_4759⟩ := aux_sym_4759 D D'
  obtain ⟨c, hc⟩ : ∃ c, c = a₁ + a₂ + a₃ := ⟨_, rfl⟩
  have h_step_23111 := aux_sym_4729.T.aux_sym_6738.aux_sym_3724 hc.le
  obtain ⟨n, aux_sym_8737, aux_sym_6786⟩ := aux_sym_6786 c (by omega) (20 * c ^ 6)
  obtain ⟨aux_sym_9729, h_step_27635⟩ := h_step_27635 c (by omega)
  obtain ⟨C₃, aux_sym_4759⟩ := aux_sym_4759 c (by omega)
  obtain ⟨c₁, b₁, aux_sym_2970⟩ := aux_sym_2970 D D' c n
  obtain ⟨b₂, aux_sym_10715⟩ := aux_sym_10715 C₃ c c₁
  obtain ⟨b₃, aux_sym_1704⟩ := aux_sym_1704 c c₁
  obtain ⟨C', aux_sym_2970⟩ := aux_sym_2970 (b₁ + b₂ + b₃) (by omega)
  obtain ⟨k₁, aux_sym_10715⟩ := aux_sym_10715 (b₁ + b₂ + b₃) C' (by omega)
  obtain ⟨k₂, aux_sym_1704⟩ := aux_sym_1704 (b₁ + b₂ + b₃) C' (by omega)
  obtain ⟨aux_sym_741, aux_sym_1361⟩ := aux_sym_1361 c₁
  have h_step_27476 : aux_sym_4729.T.aux_sym_6738 ((aux_sym_4729.T.aux_sym_10453 D).aux_decl_400 (aux_sym_4729.T.aux_sym_10453 D')) (aux_sym_4729.T.aux_sym_10453 c) (Nat.mul (Nat.pow 1000 1) (aux_sym_4729.T.aux_sym_326 7)) := inferInstance
  have h_step_47817 : aux_sym_4729.T.aux_sym_6738 ((aux_sym_4729.T.aux_sym_10453 D).aux_decl_400 (aux_sym_4729.T.aux_sym_10453 D')) (aux_sym_4729.T.aux_sym_10453 n) (Nat.mul (Nat.pow 1000 2) (aux_sym_4729.T.aux_sym_326 7)) := inferInstance
  have h_step_44087 : aux_sym_4729.T.aux_sym_6738 ((aux_sym_4729.T.aux_sym_10453 D).aux_decl_400 (aux_sym_4729.T.aux_sym_10453 D')) (aux_sym_4729.T.aux_sym_10453 aux_sym_8737) (Nat.mul (Nat.pow 1000 3) (aux_sym_4729.T.aux_sym_326 7)) := inferInstance
  have h_step_34385 : aux_sym_4729.T.aux_sym_6738 ((aux_sym_4729.T.aux_sym_10453 D).aux_decl_400 (aux_sym_4729.T.aux_sym_10453 D')) (aux_sym_4729.T.aux_sym_10453 aux_sym_9729) (Nat.mul (Nat.pow 1000 4) (aux_sym_4729.T.aux_sym_326 7)) := inferInstance
  have h_step_24161 : aux_sym_4729.T.aux_sym_6738 ((aux_sym_4729.T.aux_sym_10453 D).aux_decl_400 (aux_sym_4729.T.aux_sym_10453 D')) (aux_sym_4729.T.aux_sym_10453 C₃) (Nat.mul (Nat.pow 1000 5) (aux_sym_4729.T.aux_sym_326 7)) := inferInstance
  have h_step_35171 : aux_sym_4729.T.aux_sym_6738 ((aux_sym_4729.T.aux_sym_10453 D).aux_decl_400 (aux_sym_4729.T.aux_sym_10453 D')) (aux_sym_4729.T.aux_sym_10453 c₁) (Nat.mul (Nat.pow 1000 6) (aux_sym_4729.T.aux_sym_326 7)) := inferInstance
  have h_step_28919 : aux_sym_4729.T.aux_sym_6738 ((aux_sym_4729.T.aux_sym_10453 D).aux_decl_400 (aux_sym_4729.T.aux_sym_10453 D')) (aux_sym_4729.T.aux_sym_10453 b₁) (Nat.mul (Nat.pow 1000 7) (aux_sym_4729.T.aux_sym_326 7)) := inferInstance
  have h_step_43880 : aux_sym_4729.T.aux_sym_6738 ((aux_sym_4729.T.aux_sym_10453 D).aux_decl_400 (aux_sym_4729.T.aux_sym_10453 D')) (aux_sym_4729.T.aux_sym_10453 b₂) (Nat.mul (Nat.pow 1000 8) (aux_sym_4729.T.aux_sym_326 7)) := inferInstance
  have h_step_42382 : aux_sym_4729.T.aux_sym_6738 ((aux_sym_4729.T.aux_sym_10453 D).aux_decl_400 (aux_sym_4729.T.aux_sym_10453 D')) (aux_sym_4729.T.aux_sym_10453 b₃) (Nat.mul (Nat.pow 1000 9) (aux_sym_4729.T.aux_sym_326 7)) := inferInstance
  have h_step_46468 : aux_sym_4729.T.aux_sym_6738 ((aux_sym_4729.T.aux_sym_10453 D).aux_decl_400 (aux_sym_4729.T.aux_sym_10453 D')) (aux_sym_4729.T.aux_sym_10453 C') (Nat.mul (Nat.pow 1000 10) (aux_sym_4729.T.aux_sym_326 7)) := inferInstance
  have h_step_29738 : aux_sym_4729.T.aux_sym_6738 ((aux_sym_4729.T.aux_sym_10453 D).aux_decl_400 (aux_sym_4729.T.aux_sym_10453 D')) (aux_sym_4729.T.aux_sym_10453 k₁) (Nat.mul (Nat.pow 1000 11) (aux_sym_4729.T.aux_sym_326 7)) := inferInstance
  have h_step_52367 : aux_sym_4729.T.aux_sym_6738 ((aux_sym_4729.T.aux_sym_10453 D).aux_decl_400 (aux_sym_4729.T.aux_sym_10453 D')) (aux_sym_4729.T.aux_sym_10453 k₂) (Nat.mul (Nat.pow 1000 12) (aux_sym_4729.T.aux_sym_326 7)) := inferInstance
  have h_step_37482 : aux_sym_4729.T.aux_sym_6738 ((aux_sym_4729.T.aux_sym_10453 D).aux_decl_400 (aux_sym_4729.T.aux_sym_10453 D')) (aux_sym_4729.T.aux_sym_10453 aux_sym_741) (Nat.mul (Nat.pow 1000 13) (aux_sym_4729.T.aux_sym_326 7)) := inferInstance
  refine ⟨c₁, fun aux_sym_4323 r z aux_sym_5344 => ?_⟩
  refine ⟨n + c₁, fun j => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, k = k₁ + k₂ + 9 * c₁ ^ 2 + 4 := ⟨_, rfl⟩
  have h_step_38078 := aux_sym_4729.T.aux_sym_6738.aux_sym_3724 hk.le
  obtain ⟨e₃, h₃⟩ : ∃ e, e = (7 * aux_sym_4323 + 1 + 1) * aux_sym_741 := ⟨_, rfl⟩
  have h_step_50244 := aux_sym_4729.T.aux_sym_6738.aux_sym_3724 h₃.le
  obtain ⟨e₄, h₄⟩ : ∃ e, e = 1 + e₃ + C' + k * j + k := ⟨_, rfl⟩
  have h_step_26722 := aux_sym_4729.T.aux_sym_6738.aux_sym_3724 h₄.le
  obtain ⟨e₅, h₅⟩ : ∃ e, e = (aux_sym_8737 + (C' + e₄)) * aux_sym_9729 * 3 := ⟨_, rfl⟩
  have h_step_30958 := aux_sym_4729.T.aux_sym_6738.aux_sym_3724 h₅.le
  obtain ⟨cd, aux_sym_6357⟩ := aux_sym_6357 e₅
  obtain ⟨e₆, h₆⟩ : ∃ e, e = ((aux_sym_8737 + 1 + 1) * C' + 1 + 1) * e₅ + cd * cd := ⟨_, rfl⟩
  have h_step_28560 := aux_sym_4729.T.aux_sym_6738.aux_sym_3724 h₆.le
  have h_step_53611 : aux_sym_4729.T.aux_sym_6738 ((((aux_sym_4729.T.aux_sym_10453 D).aux_decl_400 (aux_sym_4729.T.aux_sym_10453 D')).aux_decl_400 (aux_sym_4729.T.aux_sym_10453 aux_sym_4323)).aux_decl_400 (aux_sym_4729.T.aux_sym_10453 j)) (aux_sym_4729.T.aux_sym_10453 k) (Nat.mul (Nat.pow 1000 15) (aux_sym_4729.T.aux_sym_326 7)) := inferInstance
  have h_step_44640 : aux_sym_4729.T.aux_sym_6738 ((((aux_sym_4729.T.aux_sym_10453 D).aux_decl_400 (aux_sym_4729.T.aux_sym_10453 D')).aux_decl_400 (aux_sym_4729.T.aux_sym_10453 aux_sym_4323)).aux_decl_400 (aux_sym_4729.T.aux_sym_10453 j)) (aux_sym_4729.T.aux_sym_10453 e₃) (Nat.mul (Nat.pow 1000 16) (aux_sym_4729.T.aux_sym_326 7)) := inferInstance
  have h_step_17150 : aux_sym_4729.T.aux_sym_6738 ((((aux_sym_4729.T.aux_sym_10453 D).aux_decl_400 (aux_sym_4729.T.aux_sym_10453 D')).aux_decl_400 (aux_sym_4729.T.aux_sym_10453 aux_sym_4323)).aux_decl_400 (aux_sym_4729.T.aux_sym_10453 j)) (aux_sym_4729.T.aux_sym_10453 e₄) (Nat.mul (Nat.pow 1000 17) (aux_sym_4729.T.aux_sym_326 7)) := inferInstance
  have h_step_5544 : aux_sym_4729.T.aux_sym_6738 ((((aux_sym_4729.T.aux_sym_10453 D).aux_decl_400 (aux_sym_4729.T.aux_sym_10453 D')).aux_decl_400 (aux_sym_4729.T.aux_sym_10453 aux_sym_4323)).aux_decl_400 (aux_sym_4729.T.aux_sym_10453 j)) (aux_sym_4729.T.aux_sym_10453 e₅) (Nat.mul (Nat.pow 1000 18) (aux_sym_4729.T.aux_sym_326 7)) := inferInstance
  have h_step_10777 : aux_sym_4729.T.aux_sym_6738 ((((aux_sym_4729.T.aux_sym_10453 D).aux_decl_400 (aux_sym_4729.T.aux_sym_10453 D')).aux_decl_400 (aux_sym_4729.T.aux_sym_10453 aux_sym_4323)).aux_decl_400 (aux_sym_4729.T.aux_sym_10453 j)) (aux_sym_4729.T.aux_sym_10453 cd) (Nat.mul (Nat.pow 1000 19) (aux_sym_4729.T.aux_sym_326 7)) := inferInstance
  have h_step_24337 : aux_sym_4729.T.aux_sym_6738 ((((aux_sym_4729.T.aux_sym_10453 D).aux_decl_400 (aux_sym_4729.T.aux_sym_10453 D')).aux_decl_400 (aux_sym_4729.T.aux_sym_10453 aux_sym_4323)).aux_decl_400 (aux_sym_4729.T.aux_sym_10453 j)) (aux_sym_4729.T.aux_sym_10453 e₆) (Nat.mul (Nat.pow 1000 20) (aux_sym_4729.T.aux_sym_326 7)) := inferInstance
  refine ⟨e₆ + aux_sym_8737 + aux_sym_8737 * aux_sym_9729 + 3, fun y y' U U' t B β e e' ψ P gp ex aux_sym_9054 aux_sym_8248 => ?_⟩
  obtain ⟨K, h_step_28072, aux_sym_5336, aux_sym_5555, aux_sym_6786⟩ := aux_sym_6786 P
  refine ⟨K, h_step_28072, by omega, fun p E x 𝔱 δ pp hP tor aux_sym_8744 => ?_⟩
  obtain ⟨aux_sym_7216, aux_sym_6786⟩ := aux_sym_6786 y U t E x 𝔱 δ hP tor
  refine ⟨aux_sym_7216.trans ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))),
    fun p' x' h_step_6848 δ' N h_step_16599 _ aux_sym_10146 aux_sym_7909 h_step_44966 ir hN => ?_⟩
  obtain ⟨q, hq, ⟨s⟩⟩ := aux_sym_6786 y' U' B β e e' ψ p p' x' h_step_6848 δ' N gp ex aux_sym_9054 aux_sym_8248 pp h_step_16599 aux_sym_10146 aux_sym_8744 aux_sym_7909 h_step_44966 ir hN
  have aux_sym_3759 : 0 < N := hN.1.1
  obtain ⟨W, hW⟩ : ∃ W, W = B + E + p + p' + 2 := ⟨_, rfl⟩
  rw [← hW] at hq ⊢
  have aux_sym_10278 : 2 ≤ W := by omega
  rcases h_step_27635 _ q s with h | ⟨τ₀, h⟩
  · exact Or.inl (h.trans ((aux_sym_32 hq _).trans (Nat.pow_le_pow_right (by omega) (by omega))))
  obtain ⟨τ, q₁, hq₁, h', ⟨κ⟩⟩ := aux_sym_2970 _ q s τ₀ aux_sym_5336
  replace h : N ≤ _ := h.trans (Nat.pow_le_pow_left (Nat.mul_le_mul hq h') _)
  have aux_sym_8611 : τ.N ≤ N := Nat.le_of_dvd aux_sym_3759 (prod_mem_of_finset_lem_20 _ _ fun l m => (τ.pl l m).2.2.1)
  have aux_sym_8380 : 0 < N.divisors.card := card_pos.2 ⟨1, Nat.one_mem_divisors.2 aux_sym_3759.ne'⟩
  obtain ⟨u, hu⟩ : ∃ u, u = (q₁ + W) * N.divisors.card * (Nat.log 2 N + 1) := ⟨_, rfl⟩
  have u1 : (q₁ + W) * N.divisors.card ≤ u := hu ▸ Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have aux_sym_8753 : q₁ + W ≤ u := (Nat.le_mul_of_pos_right _ aux_sym_8380).trans u1
  have u0 : 0 < u := by omega
  have up : ∀ {a b x}, x ≤ u → a ≤ b → x ^ a ≤ u ^ b := fun h l => (Nat.pow_le_pow_left h _).trans (Nat.pow_le_pow_right u0 l)
  by_cases aux_sym_7269 : τ.N ≤ u ^ e₄
  · left
    have h1 : N ^ 3 ≤ u ^ e₅ := h₅ ▸ aux_sym_32 (h.trans (aux_sym_32 (by
      rw [pow_add, pow_add]
      exact Nat.mul_le_mul (up (by omega) le_rfl) (Nat.mul_le_mul (up (by omega) le_rfl) aux_sym_7269)) _)) 3
    have h2 := (aux_sym_6357 (2 ^ Nat.log 2 N) (by positivity)).1
    rw [Nat.divisors_prime_pow Nat.prime_two, card_map, card_range] at h2
    have h3 := Nat.mul_le_mul (Nat.mul_le_mul (aux_sym_32 (aux_le_lem_4116 aux_sym_10278 (hq₁.trans (aux_sym_32 (aux_le_lem_4116 aux_sym_10278 hq
      (aux_sym_10278.trans_eq (pow_one W).symm)) _)) (pow_one W).ge) e₅) (aux_sym_6357 N aux_sym_3759).1)
      (h2.trans (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 aux_sym_3759.ne')))
    rw [← mul_pow, ← mul_pow, ← hu] at h3
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (by omega : e₆ ≤ _))
    rw [h₆, pow_add]
    refine le_trans ?_ (Nat.mul_le_mul_left _ (aux_sym_1813 aux_sym_10278 _))
    refine Nat.le_of_mul_le_mul_right (c := N * N) ?_ (by positivity)
    linarith
  right
  replace aux_sym_7269 := not_le.1 aux_sym_7269
  obtain ⟨lv, aux_sym_1133, R, R', r1, r2, aux_sym_1252, aux_sym_8663, aux_sym_1726, aux_sym_9842⟩ := aux_sym_7617 _ _ _ _ κ.g
  obtain ⟨𝒢, g1, g2⟩ := aux_sym_10715 _ _ _ _ s τ q₁ κ
  obtain ⟨aux_sym_7350, aux_sym_10007⟩ := aux_sym_5421 κ
  have n1 : κ.D₁.n ≤ c₁ := le_trans (Nat.le_add_right _ _) κ.num.2.1
  have aux_sym_7414 : κ.M ≤ N ^ 3 := (Nat.le_of_dvd (mul_pos (pow_pos κ.b.aux_sym_10091.2.1 _) (pow_pos (by omega) _)) κ.num.2.2.2.2).trans (by
    rw [pow_succ' N 2]
    exact Nat.mul_le_mul ((up (by omega) (by omega)).trans (aux_sym_7269.le.trans aux_sym_8611)) (Nat.pow_le_pow_left aux_sym_8611 2))
  have aux_sym_10091 := κ.b.aux_sym_10091.2.2.1
  obtain ⟨⟨w, emb, -⟩, -⟩ := aux_sym_5344 κ.D₁ (aux_sym_7081 ℚ κ.b.ι) (q₁ + 3) 3 κ.b.aux_sym_10091.1 n1 ⟨let ⟨a, a0, a1, a2⟩ := aux_sym_10091.1; ⟨a, a0, by omega, a2⟩,
    aux_sym_10091.2.1, aux_sym_10091.2.2.1, aux_sym_10091.2.2.2.1, aux_sym_10091.2.2.2.2.1.trans (by push_cast; omega), aux_sym_10091.2.2.2.2.2⟩ three_pos dvd_rfl (by omega)
  have aux_sym_6754 : u ≤ u ^ k := (pow_one u).ge.trans (up le_rfl (by omega))
  have aux_sym_6360 : ∀ m : ℕ, m ≤ 2 * N ^ (9 * c₁ ^ 2 + 3) → Real.log m ≤ (u ^ k : ℕ) := fun m h => hu ▸
    log_le_lem_704 (le_trans (by omega) (Nat.le_mul_of_pos_right _ aux_sym_8380)) (by omega) h
  have := Nat.pow_le_pow_left n1 2
  refine ⟨κ.D₁, κ.g.Γ, κ.M, κ.b.aux_sym_79 R, 𝒢, u ^ k, (∏ l ∈ κ.g.T, κ.g.I l) * u ^ e₃, _, set _ _ _ _ _ κ.b s.aux_sym_5284.1.fa.2.2.1 _ _ _ _ _
    (by omega) lv (fun a m => ⟨(r2 m).1, aux_sym_1133 a (r2 m)⟩) (by exact_mod_cast (by omega : 2 ≤ u ^ k)) (Nat.cast_le.2 (by omega))
    (aux_sym_6360 _ (aux_sym_7414.trans ((Nat.pow_le_pow_right aux_sym_3759 (by omega)).trans (Nat.le_mul_of_pos_left _ two_pos))))
    (aux_sym_6360 _ (aux_sym_1252.trans (Nat.mul_le_mul_left 2 ((aux_sym_32 aux_sym_7414 _).trans (Nat.pow_le_pow_right aux_sym_3759 (by omega)))))), g1 R r2 aux_sym_8663,
    κ.num.2.2.2.1, aux_sym_7414.trans (Nat.pow_le_pow_right aux_sym_3759 (by omega)), by omega, Nat.lt_succ_self _, aux_lem_29909
      (aux_sym_1361 _ _ _ _ _ q₁ _ _ _ κ.g n1 emb κ.aux_sym_1254.1 _ (aux_sym_10091.2.2.2.1 x s.aux_sym_638.1.pt.1.1) κ.aux_sym_1254.2.2) ?_ (Nat.mul_le_mul_left _ ?_),
    aux_sym_1704 _ _ _ _ s τ q₁ κ aux_sym_5555 E _ _ R R' r1 aux_sym_1726 ((up (by omega) (by omega)).trans_lt aux_sym_7269) (up (by omega) (by omega)) ?_,
    fun G _ ρ ρ' aux_sym_5381 h => ?_⟩
  · rintro _ ⟨_, m, rfl⟩
    obtain ⟨a, m', rfl⟩ := mem_image.1 m
    exact ⟨a, r2 m', (congrArg (· *ᵥ x) (L.aux_eq_lem_15563 _ _)).trans (mulVec_mulVec _ _ _).symm⟩
  · have h_step_19389 : 2 ≤ u := by omega
    rw [h₃, add_assoc]
    exact aux_sym_32 (aux_le_lem_4116      h_step_19389 (aux_sym_32 (aux_le_lem_4116 h_step_19389 (le_trans (by omega) (pow_one u).ge : q₁ ≤ _) (aux_sym_1813 h_step_19389 5)) aux_sym_4323)
      (le_trans (by omega) (pow_one u).ge)) aux_sym_741
  · rw [aux_sym_9842]
    refine Nat.le_of_mul_le_mul_left (le_trans ?_ ((Nat.mul_le_mul_left _ aux_sym_7269.le).trans aux_sym_10007)) (pow_pos κ.b.aux_sym_10091.2.1 C')
    have h1 : ((q₁ + E) * N.divisors.card) ^ k₂ ≤ u ^ k := up ((Nat.mul_le_mul_right _ (by omega)).trans u1) (by omega)
    have h2 : q₁ ^ C' ≤ u ^ C' := up (by omega) le_rfl
    have h3 : 0 < (∏ l ∈ κ.g.T, κ.g.I l) * u ^ e₃ * (u ^ k) ^ j := by positivity
    calc _ ≤ u ^ C' * (u * ((∏ l ∈ κ.g.T, κ.g.I l) * u ^ e₃ * (u ^ k) ^ j) * u ^ k) :=
          Nat.mul_le_mul h2 (Nat.mul_le_mul (aux_lem_19778 (by omega) h3) h1)
      _ = _ := by rw [h₄]; ring
  · obtain ⟨G₁, a, b, d⟩ := g2 G ρ aux_sym_5381 fun l m ϱ li => aux_sym_4759 _ q s τ l m G ρ ρ' ϱ ⟨aux_sym_5381, h⟩ li
    exact ⟨G₁, a, b.trans (up ((Nat.mul_le_mul_right _ (by omega)).trans u1) (by omega)), d⟩
end aux_sym_6671.aux_sym_6929.AuxNs2578
