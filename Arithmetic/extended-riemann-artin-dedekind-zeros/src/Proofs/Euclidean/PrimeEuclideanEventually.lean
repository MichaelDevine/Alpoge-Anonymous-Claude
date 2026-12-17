module

public import Proofs.Matrix.MatrixFilterExpLe3
public import Proofs.Euclidean.EuclideanFilterDist3
import Proofs.CoprimeModularApproximationVariant2
import Proofs.Topology.FilterExpLogLe16

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

open AuxNs1051

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {X Y : Λ → Type} [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

def AuxStruct18.AuxNs3145 {P : Type} (F : AuxStruct18 P) (x : (∀ v, X v) → ℚ) (y : Λ → P) (s H c : ℝ) : Prop :=
  ∃ᶠ l : ℕ in atTop, ∀ θ : ℝ, ∃ (D : (∀ v, Fin l → X v) → ℚ) (Z : (∀ v, Fin l → X v) → ℤ),
    (∀ z, |θ * aux_sym_9569 l x z - D z - Z z| ≤ Real.exp (-c * l)) ∧ (∀ z, |(D z : ℝ)| ≤ Real.exp (H * l)) ∧
      F.val (aux_sym_2072 D y) ≤ s * l

private theorem aux_eq_lem_2735 (Q : Type) [DecidableEq Q] (l : ℕ) :
    aux_sym_9569 l (aux_sym_4875 Q) = aux_sym_4875 (Fin l → Q) := by
  funext z
  simp only [aux_sym_9569, aux_sym_4875, funext_iff]
  rw [Finset.prod_ite_zero]
  simp [forall_comm]

private theorem log_card_le_lem_23 (K ε : ℝ) (hε : 0 < ε) :
    ∃ q₀ : ℕ, ∀ (Q : Type) [Fintype Q] [DecidableEq Q], q₀ ≤ Fintype.card Q → ∀ F : Flat, F.IsMonotoneForDyadicRestriction →
    ∀ s : ℝ,
      F.aux_sym_7087 (aux_sym_4875 Q) euclideanDef_3 (1 / 2) (1 / (Fintype.card Q : ℝ) ^ 6) ((Fintype.card Q : ℝ) ^ K) s →
      8 * ((4 - ε) * Real.log (Fintype.card Q)) ≤ s := by
  obtain ⟨q₀, hq⟩ := log_card_le_lem_30 K ε hε
  refine ⟨q₀, fun Q _ _ hQ F hF s hN => ?_⟩
  obtain ⟨D, Z, aux_sym_8274, hD, hs⟩ := hN
  obtain ⟨G, hG, h_step_40784⟩ := F.eq_of_dist_lem_4 (fun p => !₂[0, -3] + (8 : ℝ) • p) (c := 8) (by norm_num)
    fun p q => by simp [dist_smul₀]
  have h1 := hq Q hQ G (h_step_40784 _ hF) D Z (fun z => by simpa [div_eq_inv_mul] using aux_sym_8274 z) hD
  have h2 : (fun p => !₂[0, -3] + (8 : ℝ) • p) ∘ euclideanDef_4 = euclideanDef_3 := by
    funext l; ext i; simp [euclideanDef_3, euclideanDef_4, EuclideanSpace.single_apply]
  have h3 := hG (aux_sym_2072 D euclideanDef_4)
  rw [AuxStruct18.aux_eq_lem_12958, h2] at h3
  linarith

private theorem exp_of_log_card_lem_2 (F : Flat) (pos : Λ → AuxNs119) (e : aux_sym_7379 → Λ) {Q : Type} [Fintype Q]
    [DecidableEq Q] [Nonempty Q] {x : (∀ v, X v) → ℚ} {b : (∀ v, Y v) → ℚ} (hb : Integral b)
    {B s H c η acc : ℝ} {l J : ℕ}
    (hX : ∑ v, Real.log (Fintype.card (X v)) ≤ B) (hY : ∑ v, Real.log (Fintype.card (Y v)) ≤ B)
    (hb' : ∀ z, |(b z : ℝ)| ≤ Real.exp B) (hη : 0 ≤ η) (aux_sym_5952 : (J : ℝ) ≤ Real.exp (η * l))
    (h : AuxNs1756 (1 / 2) acc J (aux_sym_9569 l (push e (aux_sym_4875 Q))) (aux_sym_9569 l (aux_sym_6806 x b)))
    (ha : ∀ θ, F.aux_sym_7087 (aux_sym_9569 l x) pos θ (Real.exp (-c * l)) (Real.exp (H * l)) (s * l)) :
    F.aux_sym_7087 (aux_sym_4875 (Fin l → Q)) (pos ∘ e) (1 / 2) (acc + Real.exp ((η + 3 * B - c) * l))
      (Real.exp ((η + 3 * B + H) * l)) ((s + F.val (aux_sym_2072 b pos) + F.g pos * η) * l) := by
  have hJ' : Real.log J ≤ η * l := by
    rcases J.eq_zero_or_pos with rfl | h_step_35628
    · simp; positivity
    · exact (Real.log_le_iff_le_exp (by exact_mod_cast h_step_35628)).2 aux_sym_5952
  have key : ∀ a : ℝ, (J : ℝ) * (Fintype.card (∀ v, Fin l → X v × Y v) *
      (Real.exp (a * l) * Real.exp B ^ l)) ≤ Real.exp ((η + 3 * B + a) * l) := fun a => by
    calc _ ≤ Real.exp (η * l) * (Real.exp (2 * B * l) * (Real.exp (a * l) * Real.exp B ^ l)) := by
          gcongr; exact AuxNs167.exp_card_le_of_log_lem_2 hX hY l
      _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
  have H1 := AuxStruct18.aux_sym_7087.log_card_lem_10 h fun θ => (ha θ).aux_lem_6657 hb hb'
  have H2 := (H1.aux_sym_60 (S := push e (aux_sym_4875 (Fin l → Q))) (fun _ w i k => w k i)
    fun z => (congrFun (aux_eq_lem_2735 Q l) _).symm).aux_lem_13453 e (fun _ _ => Classical.arbitrary Q)
  refine H2.mono (add_le_add le_rfl ((key (-c)).trans_eq (by rw [← sub_eq_add_neg]))) (key H) ?_
  nlinarith [mul_le_mul_of_nonneg_left hJ' (F.aux_sym_342 pos)]

theorem Flat.subst (F : Flat) (hF : F.IsMonotoneForDyadicRestriction) (pos : Λ → AuxNs119) (e : aux_sym_7379 → Λ)
    (he : ∀ l, pos (e l) = euclideanDef_3 l)
    {Q : Type} [Fintype Q] [DecidableEq Q] [Nontrivial Q] {x : (∀ v, X v) → ℚ} {b : (∀ v, Y v) → ℚ}
    (hb : Integral b) (h : AuxNs3436 AuxNs5159.aux_decl_103 (push e (aux_sym_4875 Q)) (aux_sym_6806 x b)) {B s H c : ℝ}
    (hX : ∑ v, Real.log (Fintype.card (X v)) ≤ B) (hY : ∑ v, Real.log (Fintype.card (Y v)) ≤ B)
    (hb' : ∀ z, |(b z : ℝ)| ≤ Real.exp B) (hQ : Real.log (Fintype.card Q) ≤ B) (hc : 10 * B ≤ c)
    (ha : F.AuxNs3145 x pos s H c) : 32 * Real.log (Fintype.card Q) ≤ s + F.val (aux_sym_2072 b pos) := by
  have hu := Real.log_le_log (by norm_num)
    (by exact_mod_cast Fintype.one_lt_card : (2 : ℝ) ≤ Fintype.card Q)
  have aux_sym_7560 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ex : ∀ a b, a ≤ b - Real.log 2 → Real.exp a ≤ Real.exp b / 2 := fun a b h =>
    (Real.exp_le_exp.2 h).trans_eq (by rw [Real.exp_sub, Real.exp_log two_pos])
  generalize hud : Real.log (Fintype.card Q) = u at hu hQ ⊢
  have key : ∀ η : ℝ, 0 < η → η ≤ Real.log 2 / 2 →
      8 * ((4 - η) * u) ≤ s + F.val (aux_sym_2072 b pos) + F.g pos * η := by
    intro η hη h_step_29774
    obtain ⟨q₀, hq₀⟩ := log_card_le_lem_23 ((η + 3 * B + H) / u) η hη
    obtain ⟨n₀, -, hn₀⟩ := h η hη
    obtain ⟨l, hl, h_step_24669, hlq, hln⟩ := (ha.and_eventually ((eventually_ge_atTop 2).and
      ((eventually_ge_atTop q₀).and
        (tendsto_natCast_atTop_atTop.eventually_ge_atTop (n₀ (7 * B + 1)))))).exists
    obtain ⟨J, aux_sym_5952, hA⟩ := hn₀ (7 * B + 1) (by linarith) l hln (1 / 2)
    have H1 := exp_of_log_card_lem_2 F pos e hb hX hY hb' hη.le aux_sym_5952 hA hl
    rw [show pos ∘ e = euclideanDef_3 from funext he] at H1
    have h_step_17229 : (2 : ℝ) ≤ l := by exact_mod_cast h_step_24669
    have hc : (Fintype.card (Fin l → Q) : ℝ) = Real.exp (u * l) := by
      rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
        ← Real.exp_log (by positivity : (0 : ℝ) < Fintype.card Q), hud,
        ← Real.exp_nat_mul, mul_comm]
    have hq : q₀ ≤ Fintype.card (Fin l → Q) := by
      rw [Fintype.card_fun, Fintype.card_fin]
      exact hlq.trans (Nat.lt_pow_self Fintype.one_lt_card).le
    have h3 := hq₀ (Fin l → Q) hq F hF _ (H1.mono ?_ ?_ le_rfl)
    · rw [hc, Real.log_exp] at h3
      exact le_of_mul_le_mul_right (by linarith) (by linarith : (0 : ℝ) < l)
    · rw [hc, one_div, ← Real.exp_nat_mul, ← Real.exp_neg]
      push_cast
      linarith [ex (-(7 * B + 1) * l) (-(6 * (u * l))) (by nlinarith),
        ex ((η + 3 * B - c) * l) (-(6 * (u * l))) (by nlinarith)]
    · rw [hc, ← Real.exp_mul]
      exact le_of_eq (by field_simp [(show 0 < u by linarith).ne'])
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hd : 0 < 8 * u + F.g pos := by linarith [F.aux_sym_342 pos]
  have h1 := key _ (lt_min (by positivity) (div_pos hε hd)) (min_le_left _ _)
  have h2 := (le_div_iff₀ hd).1 (min_le_right (Real.log 2 / 2) (ε / _))
  nlinarith

private theorem eventually_le_lem_46 (A : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, A ≤ ε * m := by
  exact (tendsto_natCast_atTop_atTop.const_mul_atTop hε).eventually_ge_atTop A

theorem Flat.HasFrequentModularPowerApproximants.of_prime_finset_lem_5 {F : Flat} {x : AuxNs835 AuxNs119} {S : Finset ℕ} {s H c : ℝ}
    (h : F.HasFrequentModularPowerApproximants x S s H c) (hx : Integral x.T) (hS : ∀ p ∈ S, p.Prime) {ε : ℝ}
    (hε : 0 < ε) :
    F.AuxNs3145 x.T x.y (max s 0 + ε) (H + ε) c := by
  refine (h.and_eventually ((eventually_le_lem_46 (Real.log #S) hε).and
    (eventually_le_lem_46 (F.g x.y * Real.log #S) hε))).mono fun m ⟨⟨b, y, hy, hc⟩, h1, h2⟩ θ => ?_
  have hs' : ∀ p ∈ S, F.val (aux_sym_2072 (y p) x.y) ≤ max s 0 * m := fun p hp => by
    by_cases h0 : y p = 0
    · rw [h0, F.zero]; positivity
    · exact ((hy p hp).2.2.2 h0).trans (by gcongr; exact le_max_left _ _)
  refine (AuxStruct18.aux_sym_7087.of_pairwise_coprime_congruences S (q := fun p => p ^ b p) (fun p hp => pow_pos (hS p hp).pos _)
    (fun p hp p' hp' aux_sym_8036 => Nat.coprime_pow_primes _ _ (hS p hp) (hS p' hp') aux_sym_8036) (hx.aux_sym_9569 m)
    (fun p hp z => by obtain ⟨n, hn⟩ := (hy p hp).2.2.1 z; exact ⟨n, by exact_mod_cast hn⟩)
    (fun p hp => (hy p hp).2.1) (by positivity) hs' (fun z => by
      rw [neg_mul, Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _)]
      push_cast; exact hc z) θ).mono le_rfl ?_ (by linarith)
  rw [add_mul, Real.exp_add]
  nlinarith [Real.exp_pos (H * m), (Real.le_exp_log (#S : ℝ)).trans (Real.exp_le_exp.2 h1)]

theorem AuxStruct18.AuxNs3145.aux_decl_105 {P : Type} {F : AuxStruct18 P} {x : (∀ v, X v) → ℚ} {y : Λ → P}
    {s H c : ℝ}
    (h : F.AuxNs3145 x y s H c) (A : ∀ v, Finset (X v)) :
    F.AuxNs3145 (fun z : ∀ v, A v => x fun v => z v) y s H c := by
  exact h.mono fun l hl θ => AuxStruct18.aux_sym_7087.aux_sym_60 (hl θ) (S := aux_sym_9569 l fun z : ∀ v, A v => x fun v => z v)
    (fun v w i => (w i : X v)) fun _ => rfl

theorem AuxStruct18.AuxNs3145.move {P : Type} {F : AuxStruct18 P} {x : (∀ v, X v) → ℚ} {y : Λ → P}
    {s H c N r : ℝ} (h : F.AuxNs3145 x y s H c) (hN : ∑ v, Real.log (Fintype.card (X v)) ≤ N)
    (y' : Λ → P) (hr : 0 ≤ r)
    (hy : ∀ v, F.d (y v) (y' v) ≤ r) : F.AuxNs3145 x y' (s + r * N) H c := by
  exact h.mono fun l hl θ => (AuxStruct18.aux_sym_7087.move (hl θ) (AuxNs167.log_card_le_lem_81 hN l) y' hr hy).mono le_rfl
    le_rfl (le_of_eq (by ring))

theorem AuxStruct18.AuxNs3145.push {P Λ' : Type} [Fintype Λ'] [DecidableEq Λ'] {F : AuxStruct18 P}
    {x : (∀ v, X v) → ℚ}
    (f : Λ → Λ') {y : Λ' → P} {s H c : ℝ} (h : F.AuxNs3145 x (y ∘ f) s H c) :
    F.AuxNs3145 (aux_sym_4249.push f x) y s H c := by
  exact h.mono fun l hl θ => AuxStruct18.aux_sym_7087.aux_sym_724 f (hl θ) (fun v w i => w i v) fun _ => rfl

theorem AuxStruct18.AuxNs3145.aux_sym_9569 {P : Type} {F : AuxStruct18 P} {x : (∀ v, X v) → ℚ} (hx : Integral x)
    {y : Λ → P} {s H c : ℝ}
    (h : F.AuxNs3145 x y s H c) {ϱ : ℕ} (h_step_2350 : 0 < ϱ) {ε : ℝ} (hε : 0 < ε) :
    F.AuxNs3145 (aux_sym_4249.aux_sym_9569 ϱ x) y (ϱ * s + ε) (ϱ * H + ε) (ϱ * c - ε) := by
  obtain ⟨A, -, hA⟩ := AuxNs167.exp_le_lem_7 x
  obtain ⟨T, h_step_23456⟩ : ∃ T, T = max 0 (max (c + A) (max (A - H) (F.val (aux_sym_2072 x y) - s))) := ⟨_, rfl⟩
  obtain ⟨hT, t1, t2, aux_sym_9222⟩ : 0 ≤ T ∧ c + A ≤ T ∧ A - H ≤ T ∧ F.val (aux_sym_2072 x y) - s ≤ T := by simp [h_step_23456]
  obtain ⟨L₀, h_step_39855⟩ := eventually_atTop.1 (eventually_le_lem_46 (ϱ * T) hε)
  rw [AuxStruct18.AuxNs3145, frequently_atTop] at h ⊢
  intro L
  obtain ⟨m, hm, hP⟩ := h (max L L₀ * ϱ)
  have h_step_9496 : max L L₀ ≤ m / ϱ := (Nat.le_div_iff_mul_le h_step_2350).2 hm
  refine ⟨m / ϱ + 1, by omega, fun θ => ?_⟩
  have hr : ((ϱ - m % ϱ : ℕ) : ℝ) ≤ ϱ := by exact_mod_cast Nat.sub_le _ _
  have hml : m + (ϱ - m % ϱ) = (m / ϱ + 1) * ϱ := by
    have := Nat.div_add_mod m ϱ; have := Nat.mod_lt m h_step_2350; rw [add_mul, one_mul, mul_comm]; omega
  have hK := h_step_39855 (m / ϱ + 1) (by omega)
  have H1 := AuxStruct18.aux_sym_7087.aux_sym_287 (hP θ) hx hA hml
  rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add] at H1
  generalize m / ϱ + 1 = l at H1 hK hml ⊢
  generalize ϱ - m % ϱ = r at H1 hr hml
  have hm' : (m : ℝ) = l * ϱ - r := by rw [eq_sub_iff_add_eq]; exact_mod_cast hml
  have h_step_16153 : ∀ a ≤ T, (r : ℝ) * a ≤ ϱ * T := fun a ha => by
    nlinarith [mul_le_mul_of_nonneg_left ha r.cast_nonneg]
  rw [hm'] at H1
  refine H1.mono ?_ ?_ ?_
  · rw [Real.exp_le_exp]; nlinarith [h_step_16153 _ t1]
  · rw [Real.exp_le_exp]; nlinarith [h_step_16153 _ t2]
  · nlinarith [h_step_16153 _ aux_sym_9222]

end aux_sym_4249
