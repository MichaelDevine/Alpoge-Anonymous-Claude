module

public import Proofs.Finset.LogFinsetCard41
public import Proofs.Finset.FinsetCard40

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AuxNs1489

def aux_sym_6869 (K E Y : ℕ) : AuxNs6451 := ⟨E, K * Y, K * Y, 0, Y⟩

section aux_lem_13769
variable (p q : AuxNs6451)
@[simp] lemma aux_eq_lem_4027 : (p + q).aux_sym_2 = p.aux_sym_2 + q.aux_sym_2 := rfl
@[simp] lemma aux_eq_lem_7509 : (p + q).cm = p.cm + q.cm := rfl
@[simp] lemma aux_eq_lem_9949 : (p + q).s = p.s + q.s := rfl
@[simp] lemma aux_eq_lem_12692 : (p + q).α = p.α + q.α := rfl
@[simp] lemma aux_eq_lem_14578 : (p + q).S = p.S + q.S := rfl
end aux_lem_13769

lemma aux_lem_27978 {aux_sym_2504 : Frame} {i₀ i₁ i e h : ℕ} (H : aux_sym_2504.Flat i₀ i₁ h) (a : i₀ ≤ i) (b : i + e ≤ i₁) :
    aux_sym_2504.Flat i (i + e) h := H.aux_sym_60 a ((Nat.le_add_right i e).trans b) b

lemma aux_le_lem_1915 {a b : ℕ} (h : a ≤ b) : aux_sym_6360 a ≤ aux_sym_6360 b :=
  Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.log_mono_right h)) 3

lemma aux_le_lem_3930 (a : ℕ) : 1 ≤ aux_sym_6360 a := Nat.one_le_pow _ _ (Nat.succ_pos _)

variable [V : Val] {aux_sym_2504 : Frame} {T h i W W' N N' τ τ' v v' b b' k : ℕ} {p q : AuxNs6451}

lemma aux_sym_207.mono (H : aux_sym_207 aux_sym_2504 T h i p W N τ v) (e : p.Le q) (hF : aux_sym_2504.Flat i (i + q.aux_sym_2) h) (h1 : W' ≤ W) (h2 : N' ≤ N)
    (h3 : τ' ≤ τ) (h4 : v' ≤ v) : aux_sym_207 aux_sym_2504 T h i q W' N' τ' v' := fun Q J AuxStruct224 Kv _ _ _ _ a b c d =>
  (H Q J AuxStruct224 Kv (a.trans h1) (b.trans h2) (c.trans h3) (d.trans h4)).mono e hF

lemma aux_sym_5273.mono (H : aux_sym_5273 aux_sym_2504 T h i p W N b) (e : p.Le q) (hF : aux_sym_2504.Flat i (i + q.aux_sym_2) h) (h1 : W' ≤ W) (h2 : N' ≤ N)
    (h3 : b' ≤ b) : aux_sym_5273 aux_sym_2504 T h i q W' N' b' := fun Q J AuxStruct224 Kv _ _ _ _ a b c =>
  (H Q J AuxStruct224 Kv (a.trans h1) (b.trans h2) (c.trans h3)).mono e hF

lemma aux_sym_5273.aux_decl_189 (hN : N ≤ 2 ^ k) : aux_sym_5273 aux_sym_2504 T h i ⟨0, 0, W * (1000 * N * (b + 1) * (k + 1) ^ 2), 0, 0⟩ W N b := by
  intro Q J AuxStruct224 Kv _ _ _ _ hQ aux_sym_5952 hb
  have hp : auxDef_9346 (W * (1000 * N * (b + 1) * (k + 1) ^ 2)) fun x : Q × J × (AuxStruct224 ⊕ Kv) → F =>
      ∏ q, AuxNs288 fun p => x (q, p) := by
    let := Val.aux_sym_209
    refine aux_lem_18852 (card_prod_lem_3 fun q => aux_lem_20789 (card_lem_135 (aux_sym_5952.trans hN)) fun p => (q, p)) ?_
    gcongr
  exact Box.aux_decl_157 (@aux_sym_4497.aux_decl_367 Val.aux_sym_209 _ _ _ _ _ hp) fun x => AuxNs5954.aux_decl_100 fun g => AuxNs5954.aux_decl_100 fun q => AuxNs5954.aux_sym_294 _

lemma aux_sym_5273.aux_decl_11 (H : aux_sym_5273 aux_sym_2504 T h i p W N b) (hN : N ≤ 2 ^ k) (hb : τ + v + 2 * k + 3 ≤ b) :
    aux_sym_207 aux_sym_2504 T h i (p + ⟨0, W * N * b, W * N * b + W * N * b, 0, 0⟩) W N τ v := by
  intro Q J AuxStruct224 Kv _ _ _ _ hQ aux_sym_5952 ht aux_sym_6589
  refine Box.use ((card_lem_9 T k Q J AuxStruct224 Kv (aux_sym_5952.trans hN)).mono ?_ le_rfl ?_) (H _ _ _ _ hQ aux_sym_5952 ?_)
  · gcongr; omega
  · gcongr; omega
  · simp; omega

lemma aux_lem_7050 {G β L B n d τ₁ τ₂ s a : ℕ} (aux_sym_4746 : 0 < G) (h_step_31829 : 0 < β) (aux_sym_9577 : 0 < B) (hN : N ≤ G * B * β)
    (aux_sym_6589 : b' + 1 ≤ L * d) (hb : L * d + b' + 1 ≤ b) (hn : B + L * 2 ^ d ≤ n) (h1 : n * β ≤ 2 ^ τ₁)
    (h2 : G * n ≤ 2 ^ τ₂) (hs : 10 ^ 8 * (L + 1) * W * (G * n * β) * (b + τ₁ + τ₂) ≤ s)
    (ha : 10 * L * W * (G * n * β) * (b + τ₁ + τ₂) ≤ a)
    (H : aux_sym_207 aux_sym_2504 T h i p (W * (L * G)) (2 * (n * β)) τ₁ b)
    (H' : aux_sym_207 aux_sym_2504 T h (i + p.aux_sym_2) q (W * L) (2 * (G * n)) τ₂ (β * b)) (hF : aux_sym_2504.Flat i (i + (p.aux_sym_2 + q.aux_sym_2)) h) :
    aux_sym_5273 aux_sym_2504 T h i (p + q + ⟨0, a, s + a, 0, 0⟩) W N b' := by
  intro Q J AuxStruct224 Kv _ _ _ _ hQ aux_sym_5952 ht
  have R := card_lem_138 (T := T) (b := b) Q J AuxStruct224 Kv aux_sym_4746 h_step_31829 aux_sym_9577 (aux_sym_5952.trans hN) (le_trans (by omega) aux_sym_6589)
    (le_trans (by omega) hb) hn h1 h2
  refine Box.use (R.mono (le_trans (by gcongr) hs) le_rfl (le_trans (by gcongr) ha)) (Box.both (H _ _ _ _ ?_ ?_ ?_ ?_)
    (H' _ _ _ _ ?_ ?_ ?_ ?_) (fun x => AuxNs5954.aux_decl_100 fun g => AuxNs5954.aux_decl_100 fun q => AuxNs5954.aux_sym_294 _)
    (fun x => AuxNs5954.aux_decl_100 fun g => AuxNs5954.aux_decl_100 fun q => AuxNs5954.aux_sym_294 _) hF)
  all_goals simp only [Fintype.card_prod, Fintype.card_fin, le_refl]
  all_goals gcongr

end AuxNs1489
end
end aux_sym_4249.AuxNs385
