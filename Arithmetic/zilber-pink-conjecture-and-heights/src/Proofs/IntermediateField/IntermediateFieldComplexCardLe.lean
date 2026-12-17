import Proofs.Scheme.SchemeIntermediateFieldMvpoly5
import Proofs.IntermediateField.IntermediateFieldMvpolyComplexLe4
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix54

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace aux_sym_4729.AuxNs6332.aux_sym_10287
open aux_sym_6671 aux_sym_4729.K aux_sym_4729.U.aux_sym_3755 aux_sym_4729.F.aux_sym_1183

theorem aux_lem_805 {b₀ b k κ : ℕ} (n δ e : ℕ) (h : 16 ≤ b) (l₀ : b₀ ≤ b) (l₁ : k ≤ b) (l : 16 * b * b ≤ κ) :
    aux_sym_8248 3 b * ((aux_sym_8248 3 b₀ * (aux_decl_357 n b₀ (k * δ + 1) (16 * b₀ * (b * e)) + 1)) ^ 8 +
      (aux_sym_8248 3 b₀ * (aux_decl_357 n b₀ (k * δ + 1) (16 * b₀ * 1) + 1)) ^ 8 + 1) ^ b ≤ aux_sym_1797 n κ δ e := by
  unfold aux_decl_357 aux_sym_1797
  have q : 256 * b ≤ κ := le_trans (by nlinarith) l
  have aux_sym_1323 : k * δ ≤ κ * δ := Nat.mul_le_mul_right δ (by omega)
  have aux_sym_1492 : 16 * b₀ * (b * e) ≤ κ * e := (mul_assoc _ _ _).ge.trans
    (Nat.mul_le_mul_right e ((Nat.mul_le_mul_right b (Nat.mul_le_mul_left 16 l₀)).trans l))
  have aux_sym_4257 : κ ≤ κ * κ := Nat.le_mul_self κ
  have aux_sym_9620 : κ * δ + κ * e + κ * κ ≤ (δ + e + κ) ^ 2 := by nlinarith [Nat.zero_le (δ * δ), Nat.zero_le (δ * e), Nat.zero_le (e * e)]
  have u : k * δ + 1 + 16 * b₀ * (b * e) + b₀ ≤ (δ + e + κ) ^ 2 := by omega
  have u' : k * δ + 1 + 16 * b₀ * 1 + b₀ ≤ (δ + e + κ) ^ 2 := by omega
  have aux_sym_4128 : κ ≤ δ + e + κ := le_add_self
  generalize δ + e + κ = x at *
  have z := F.aux_sym_1183.aux_le_lem_8309 (2 + (n ^ 2 + 60)) x
  have w : aux_sym_8248 3 b ≤ aux_sym_8248 (2 + (n ^ 2 + 60)) x := F.aux_sym_1183.aux_le_lem_3308 (by omega) (by omega)
  have v : ∀ {t}, t ≤ x ^ 2 → (aux_sym_8248 3 b₀ * (aux_sym_8248 (n ^ 2 + 60) t + 1)) ^ 8 ≤ aux_sym_8248 (2 + (n ^ 2 + 60)) x ^ 24 := fun u => by
    have v := (F.aux_sym_1183.aux_le_lem_3308 (le_refl (n ^ 2 + 60)) (u.trans (F.aux_sym_1183.aux_sym_6826 (by omega) (by omega)))).trans_eq (aux_eq_lem_7971 ..).symm
    generalize aux_sym_8248 (2 + (n ^ 2 + 60)) x = y at *
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul ((aux_le_lem_6580 3 l₀).trans w) ((Nat.succ_le_succ v).trans
      (by nlinarith : y + 1 ≤ y * y))) 8).trans_eq (by ring)
  have v1 := v u
  have v2 := v u'
  refine le_trans ?_ (((F.aux_sym_1183.aux_sym_6826 (k := 1 + 25 * b) (by omega) (by omega)).trans_eq (aux_eq_lem_7971 (2 + (n ^ 2 + 60)) 2 x).symm).trans
    (F.aux_sym_1183.aux_le_lem_3308 (by omega) le_rfl))
  generalize aux_sym_8248 (2 + (n ^ 2 + 60)) x = y at *
  have p : 0 < y ^ 24 := pow_pos (by omega) _
  have p' : y ^ 24 * 3 ≤ y ^ 25 := Nat.mul_le_mul_left _ (by omega)
  rw [pow_add, pow_one, pow_mul]
  exact Nat.mul_le_mul w (Nat.pow_le_pow_left (by omega) b)

theorem top : auxDef_6280 := fun sp fl _ fr mv aux_sym_1850 aux_sym_10448 aux_sym_6746 F ok n L J M s m sl M0 aux_sym_7414 l r θ ζ aux_sym_1403 => by
  have g := ok.aux_sym_8744.1.toAuxStruct114
  have b : aux_sym_6058 (s + 65536) := le_add_self
  have o : ∀ i, s ≤ (aux_sym_6872 g b).aux_sym_326 i := fun i => le_self_add.trans ((aux_sym_6872 g b).up (Nat.zero_le i))
  have aux_sym_8008 : ∀ i, aux_sym_270 L ((aux_sym_6872 g b).aux_sym_326 i) := fun i => ⟨sl.1.trans (o i), fun a j k => (sl.2 a j k).trans (Int.ofNat_le.2 (o i))⟩
  obtain ⟨J', aux_sym_7167, aux_sym_4350⟩ := ok.aux_sym_3129 n L _ b (aux_sym_8008 0) J m
  obtain ⟨θ', aux_sym_1403, back⟩ := mv n L J m J' aux_sym_7167 M s r θ ζ aux_sym_1403
  refine back _ _ ?_
  clear back
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : AuxStruct54, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J' := ⟨⟨n, L, J', connectedComponentIn_subset _ _ aux_sym_7167⟩, rfl, .rfl, .rfl⟩
  subst e e'
  have sd : aux_sym_2788 D ((aux_sym_6872 g b).aux_sym_326 1) := ⟨(aux_sym_6872 g b).aux_sym_8675 1, aux_sym_8008 1, aux_sym_4350⟩
  have lv : AuxNs34 M ((aux_sym_6872 g b).aux_sym_326 1) := ⟨M0, aux_sym_7414, l.trans (o 1)⟩
  obtain ⟨S, N, aux_sym_6833⟩ := aux_exists_lem_475 ok.aux_sym_5355
  have e2 := (aux_sym_6872 g b).aux_decl_289 1
  have u0 : aux_sym_849 ((aux_sym_6872 g b).aux_sym_326 1) ≤ (aux_sym_6872 g b).aux_sym_326 2 := (ok.aux_sym_8744.1.aux_sym_1305 _).trans e2.ge
  obtain ⟨n1, ⟨k₀, aux_sym_6544, bs⟩, -, aux_sym_9071, -⟩ := N.nm D M _ sd lv
  have : aux_sym_2733 (aux_sym_6872 g b) ((S.C D).r M) 2 := ⟨n1.trans u0⟩
  have : aux_sym_2733 (aux_sym_6872 g b) r 0 := ⟨aux_sym_1403.card.trans (o 0)⟩
  obtain ⟨Θ, k, a, aux_sym_5336, ch, aux_sym_7635, aux_sym_7769⟩ := aux_sym_1850 D M k₀ _ _ r θ' _ ζ M0 aux_sym_7414 bs ((aux_sym_6872 g b).aux_sym_8675 2) (aux_sym_6544.trans u0) (aux_lem_9369 aux_sym_1403 (o 2))
  have : aux_sym_2733 (aux_sym_6872 g b) k 2 := ⟨aux_sym_5336⟩
  obtain ⟨α, a1, a2, a3⟩ := G.aux_eq_lem_11999 (D := D) (E := D) (fun i => i) (fun _ _ => rfl) (fun _ u => u) sd.1
  have gp := N.aux_sym_8744 D D α 0 M M _ sd sd lv lv a1 (fun _ => aux_lem_1807 sd.1 (mul_zero (0 : ℝ))) a2
  simp only [a3] at gp
  have aux_sym_8322 : aux_sym_7604 ((aux_sym_6872 g b).aux_sym_326 9) (· ∈ aux_sym_10149 D.X ((S.C D).θ M)) := P.aux_lem_13039 ((((aux_sym_7622.aux_decl_157 (s := aux_sym_6872 g b) (P.aux_lem_13039 gp u0)).comp _
    (fun x => (x, x)) _).aux_decl_314 fun _ x => ⟨fun ⟨y, m, s, s0, e⟩ => ⟨y, m, s, s, s0, s0, Prod.ext e e⟩,
      fun ⟨y, m, s, _, s0, _, e⟩ => ⟨y, m, s, s0, congrArg Prod.fst e⟩⟩).h) ((aux_sym_6872 g b).up (by decide))
  have B := ((S.C D).base M M0 aux_sym_7414).1
  obtain ⟨a', x1, aux_sym_9368⟩ := aux_sym_10448 D M _ _ _ M0 aux_sym_7414 B _ k a ch.hom.1 ch.hom.2 aux_sym_7635 _ ((aux_sym_6872 g b).aux_sym_8675 9) (aux_sym_5 _ _ _) (aux_sym_5 _ _ _) (aux_sym_5 _ _ _) aux_sym_8322
    (P.aux_lem_13039 aux_sym_7769 (aux_sym_4865 g b 2 7 le_rfl))
  obtain ⟨-, -, ξ, aux_sym_7014, aux_sym_619, aux_sym_2634, -⟩ := fl ((aux_sym_6872 g b).aux_sym_326 19) {z | aux_sym_1701 ((aux_sym_6872 g b).aux_sym_326 19) z} ((aux_sym_6872 g b).aux_sym_8675 19) fun _ => id
  have aux_sym_6603 : ∀ z, aux_sym_1701 ((aux_sym_6872 g b).aux_sym_326 19) z → z ∈ IntermediateField.adjoin ℚ {ξ} := fun z h => aux_sym_2634 ▸ IntermediateField.subset_adjoin _ _ h
  have aux_sym_4428 := G.aux_le_lem_10362 g ok.aux_sym_8744.2 s b
  have aux_sym_6691 : 65536 ≤ (aux_sym_6872 g b).aux_sym_326 2 := (aux_sym_6872 g b).aux_sym_8675 2
  have aux_sym_10990 := ok.aux_sym_10990 D _ M _ sd (aux_sym_6833 D) lv
  have aux_sym_822 := ok.aux_sym_822 D _ M _ sd (aux_sym_6833 D) lv
  beta_reduce at aux_sym_10990 aux_sym_822
  rw [show F ((aux_sym_6872 g b).aux_sym_326 1) = (aux_sym_6872 g b).aux_sym_326 2 from e2.symm] at aux_sym_10990 aux_sym_822
  refine aux_lem_30470 (aux_sym_6746 D M _ r _ θ' Θ k _ a' ξ ζ ((aux_sym_6872 g b).aux_sym_326 20) _ _ _ ⟨ch.cone, ⟨ch.hom.1, fun m => (x1 m).1⟩,
    fun y u => G.aux_lem_29024 (ch.par y u) (aux_sym_9368 y u), ch.inv⟩ (aux_sym_5 _ _ _) (aux_sym_5 _ _ _) (aux_sym_5 _ _ _) (aux_sym_5 _ _ _) (aux_lem_27089 aux_sym_7014 (aux_sym_4865 g b 19 1 le_rfl)) ?_
    (fun m i => aux_sym_6603 _ (aux_lem_27089 ((x1 m).2.2 i) (aux_sym_4865 g b 9 10 le_rfl)))
    (fr D M _ _ _ M0 aux_sym_7414 B ξ _ _ aux_sym_619.tower_top.isAlgebraic (sp S D M M0 aux_sym_7414 ξ (aux_sym_6603 _ (aux_lem_27089 aux_sym_9071 (u0.trans (aux_sym_6872 g b).up)))) aux_sym_10990 aux_sym_822 (by omega)
      (aux_sym_5 _ _ _)) fun δ e => aux_lem_805 _ δ e (aux_sym_5 _ _ _) (aux_sym_6872 g b).up (aux_sym_5 _ _ _) ((aux_sym_5 (aux_sym_6872 g b) _ 99).trans aux_sym_4428)) (by omega)
    ((aux_sym_5 (aux_sym_6872 g b) _ 99).trans aux_sym_4428)
  obtain ⟨P, p0, -, p⟩ := aux_sym_1403.alg
  by_contra k
  exact p0 (algebraicIndependent_iff.1 (algebraicIndependent_unique_type_iff.2
    fun a => k ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 a)) P p)

end aux_sym_4729.AuxNs6332.aux_sym_10287
