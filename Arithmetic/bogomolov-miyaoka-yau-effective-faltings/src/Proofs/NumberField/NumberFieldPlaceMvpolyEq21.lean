import Proofs.Galois.GaloisNumberFieldPlace2
import Proofs.Galois.GaloisIntermediateFieldNumberField23
import Proofs.MvPolynomial.MvpolyPolyMatrix83

noncomputable section

namespace aux_sym_5167.aux_sym_7962.Cone
open MvPolynomial NumberField aux_sym_5167.V.aux_sym_7037

section Values
variable {K E : Type} [Field K] [Field E] (z : aux_sym_3292 K E)

private lemma aux_sym_6400 {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by simp [aux_sym_3292.val, h]

private lemma aux_sym_290 : z.val 0 = 0 := by
  rw [aux_sym_6400 z z.A.zero_mem]; exact map_zero z.φ

private lemma aux_lem_585 {y y' : K} (h : y ∈ z.A) (h' : y' ∈ z.A) : z.val (y * y') = z.val y * z.val y' := by
  rw [aux_sym_6400 z h, aux_sym_6400 z h', aux_sym_6400 z (z.A.mul_mem h h')]; exact map_mul z.φ ⟨y, h⟩ ⟨y', h'⟩

private lemma aux_lem_531 {y : K} (h : y ∈ z.A) (k : ℕ) : z.val (y ^ k) = z.val y ^ k := by
  rw [aux_sym_6400 z h, aux_sym_6400 z (z.A.pow_mem h k)]; exact map_pow z.φ ⟨y, h⟩ k

private lemma aux_sym_63 {y : K} (h : y ∈ z.A) (h' : y⁻¹ ∈ z.A) (h0 : y ≠ 0) :
    z.val y⁻¹ = (z.val y)⁻¹ ∧ z.val y ≠ 0 := by
  have h1 : z.val y * z.val y⁻¹ = 1 := by
    rw [← aux_lem_585 z h h', mul_inv_cancel₀ h0, aux_sym_6400 z z.A.one_mem]; exact map_one z.φ
  exact ⟨eq_inv_of_mul_eq_one_right h1, left_ne_zero_of_mul_eq_one h1⟩

private lemma aux_eq_lem_201 {y : K} (h : y ∈ z.A) (h' : y⁻¹ ∈ z.A) (h0 : y ≠ 0) (k : ℤ) :
    y ^ k ∈ z.A ∧ z.val (y ^ k) = z.val y ^ k := by
  obtain ⟨aux_sym_6589, -⟩ := aux_sym_63 z h h' h0
  cases k with
  | ofNat k => simpa using ⟨z.A.pow_mem h k, aux_lem_531 z h k⟩
  | negSucc k =>
    rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow, ← aux_sym_6589]
    exact ⟨z.A.pow_mem h' _, aux_lem_531 z h' _⟩

private lemma aux_sym_10227 {σ : Type} (w : σ → K) (hw : ∀ i, w i ∈ z.A) (P : MvPolynomial σ ℤ) :
    aeval w P ∈ z.A ∧ z.val (aeval w P) = aeval (z.val ∘ w) P := by
  have hsub : aeval w P = z.A.subtype.toIntAlgHom (aeval (fun i => (⟨w i, hw i⟩ : z.A)) P) := by
    rw [MvPolynomial.comp_aeval_apply]; rfl
  refine ⟨hsub ▸ Subtype.prop _, ?_⟩
  have aux_sym_1515 : z.val ∘ w = fun i => z.φ.toIntAlgHom ⟨w i, hw i⟩ := funext fun i => aux_sym_6400 z (hw i)
  rw [aux_sym_1515, ← MvPolynomial.comp_aeval_apply, aux_sym_6400 z (hsub ▸ Subtype.prop _)]
  exact congrArg z.φ (Subtype.ext (hsub.trans rfl))

end Values

private lemma aeval_of_mvpoly_lem_11 {K L σ : Type} [Field K] [Field L] (ι : K →+* L) (w : σ → K) (P : MvPolynomial σ ℤ) :
    ι (aeval w P) = aeval (ι ∘ w) P :=
  MvPolynomial.comp_aeval_apply w ι.toIntAlgHom P

private lemma aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (hg : g ≤ g')
    (h : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, hb, hx⟩ := h
  exact ⟨H, hH, (aux_lem_31905 _ Unit g g' H H).1 hg hb, hx⟩


private def aux_sym_6047.auxDef_4941 {n : ℕ} (X : aux_sym_6047 n) : AuxNs1828 := { K := X.K, τ := Fin n, y := X.τ, indep := X.basis.1 }

section Growth
variable {G G' : ℕ → ℕ}

private lemma aux_lt_lem_966 (hG : aux_sym_8606 G) (b : ℕ) : b < G b :=
  lt_of_lt_of_le ((by omega : b < b + 2).trans_le (Nat.le_self_pow (by omega) _)) (hG.2 b)

private lemma aux_le_lem_4163 (hG : aux_sym_8606 G) {i k b b' : ℕ} (hik : i ≤ k) (hb : b ≤ b') : G^[i] b ≤ G^[k] b' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hik
  rw [Function.iterate_add_apply]
  refine hG.1.iterate i (hb.trans ?_)
  clear hik
  induction d with
  | zero => exact le_rfl
  | succ d ih => rw [Function.iterate_succ_apply']; exact ih.trans (aux_lt_lem_966 hG _).le

private lemma aux_le_lem_6217 (h : Lift G G') {i b x : ℕ} (hx : x ≤ G^[i] b) (hi : i ≤ 99) : x ≤ G' b :=
  (hx.trans (aux_le_lem_4163 h.1 hi le_rfl)).trans (h.2 b)

end Growth

section Bounds
variable {σ : Type}

private lemma aux_sym_6714 {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : aux_sym_388 g P) : aux_sym_388 g' P :=
  (aux_lem_31905 σ Unit g g' P P).1 h hP

private lemma mvpoly_lem_75 (g : ℕ) : aux_sym_388 g (C 1 : MvPolynomial σ ℤ) :=
  (aux_lem_31905 σ Unit g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)

private lemma mvpoly_lem_226 (i : σ) : aux_sym_388 1 (X i : MvPolynomial σ ℤ) :=
  (aux_lem_31905 σ Unit 1 1 0 0).2.2.1 i

private lemma mvpoly_lem_247 (i : σ) (k : ℕ) : aux_sym_388 k (X i ^ k : MvPolynomial σ ℤ) := by
  simpa using (aux_lem_31905 σ Unit 1 1 (X i) 0).2.2.2.2.2.2.2.1 (mvpoly_lem_226 i) k

private lemma aux_lem_8754 {g g' : ℕ} {P P' : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) (hP' : aux_sym_388 g' P') :
    aux_sym_388 (g + g') (P * P') :=
  (aux_lem_31905 σ Unit g g' P P').2.2.2.2.2.2.1 hP hP'

end Bounds

section AuxNs6858
variable {G : ℕ → ℕ} {n : ℕ} (X : aux_sym_6047 n)

private lemma of_mvpoly_aeval_lem_8 (hR : AuxNs32.aux_sym_309 G) {ι : Type} {g : ℕ} (w : ι → X.K)
    (hw : ∀ l, aux_sym_9536 g X.τ (w l)) (P P' : MvPolynomial ι ℤ) (hP : aux_sym_388 g P) (hP' : aux_sym_388 g P')
    (h0 : aeval w P' ≠ 0) {y : X.K} (hy : aeval w P' * y = aeval w P) : aux_sym_9536 (G g) X.τ y :=
  (hR X.auxDef_4941 g ι).1 w y hw ⟨P, P', hP, hP', h0, hy⟩

private lemma aux_lem_26811 (hA : AuxNs32.AuxNs2804 G) {g : ℕ} {y : X.K} (hy : aux_sym_9536 g X.τ y) :
    aux_sym_9536 (G g) X.τ y⁻¹ :=
  (hA X.auxDef_4941 g y y hy hy).2.2.2.1

private lemma aux_lem_12022 (hR : AuxNs32.aux_sym_309 G) {g : ℕ} {a u : X.K} (ha : aux_sym_9536 g X.τ a)
    (hu : aux_sym_9536 g X.τ u) (ha0 : a ≠ 0) (k : ℤ) (hk : k.natAbs + 1 ≤ g) :
    aux_sym_9536 (G g) X.τ (a ^ k * u) := by
  have hw : ∀ l, aux_sym_9536 g X.τ (![a, u] l) := by intro l; fin_cases l <;> assumption
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · refine of_mvpoly_aeval_lem_8 X hR ![a, u] hw (MvPolynomial.X 0 ^ k * MvPolynomial.X 1) (C 1)
      (aux_sym_6714 (by simp at hk; omega) (aux_lem_8754 (mvpoly_lem_247 0 k) (mvpoly_lem_226 1))) (mvpoly_lem_75 g)
      (by simp) ?_
    simp
  · refine of_mvpoly_aeval_lem_8 X hR ![a, u] hw (MvPolynomial.X 1) (MvPolynomial.X 0 ^ k) (aux_sym_6714 (by omega) (mvpoly_lem_226 1))
      (aux_sym_6714 (by simp at hk; omega) (mvpoly_lem_247 0 k)) (by simpa using pow_ne_zero k ha0) ?_
    simp [zpow_neg, zpow_natCast, pow_ne_zero k ha0]

end AuxNs6858

private lemma aux_eq_lem_4565 {K E : Type} [Field K] [Field E] (Q : System) (z : aux_sym_3292 K E) {a : K} (ha : a ∈ z.A)
    (ha' : a⁻¹ ∈ z.A) (ha0 : a ≠ 0) {u : Fin Q.N → K} (hu : ∀ i, u i ∈ z.A) (i : Fin Q.N) :
    Q.aux_sym_226 a⁻¹ u i ∈ z.A ∧ z.val (Q.aux_sym_226 a⁻¹ u i) = Q.aux_sym_226 (z.val a)⁻¹ (z.val ∘ u) i := by
  obtain ⟨hm, aux_sym_6589⟩ := aux_eq_lem_201 z ha ha' ha0 (-Q.wt i)
  have he : Q.aux_sym_226 a⁻¹ u i = a ^ (-Q.wt i) * u i := by simp [System.aux_sym_226, inv_zpow']
  rw [he]
  refine ⟨z.A.mul_mem hm (hu i), ?_⟩
  rw [aux_lem_585 z hm (hu i), aux_sym_6589]
  simp [System.aux_sym_226, inv_zpow']

theorem aux_lem_12393 : auxDef_3396 := by
  intro hML G G' h_step_51950 aux_sym_9614 _ h_step_49886 s
  obtain ⟨hA, hR, -⟩ := aux_sym_9614
  have hG : aux_sym_8606 G := h_step_51950.1
  refine ⟨G s, (aux_lt_lem_966 hG s).le, aux_le_lem_6217 h_step_51950 (i := 1) le_rfl (by norm_num), ?_⟩
  intro s₂ n m j L Q X F E _ _ _ _ _ z x f p hQ h_step_41950 h_step_6888 hs₂ aux_sym_706 aux_sym_6822 hgen h_step_39156 hp
  have h_step_32532 := h_step_41950
  obtain ⟨hQs, hSp, h_step_16026, h_step_50592⟩ := h_step_32532
  have hxs : ∀ q, aux_sym_9536 s X.τ (x q) := (h_step_50592 _ (hQ.point X.K x h_step_16026.1).1).1.2
  have h_step_54928 : s ≤ s₂ := by have := aux_lt_lem_966 hG s; omega
  have hmem : ∀ {g : ℕ} {k : ℕ} {y : X.K}, g ≤ G^[k] s₂ → k ≤ 99 → aux_sym_9536 g X.τ y → y ∈ z.A :=
    fun hg hk hy => hgen _ (aux_sym_10705 (aux_le_lem_6217 h_step_51950 hg hk) hy)
  have h_step_22058 : G s ≤ G^[1] s₂ := hG.1 h_step_54928
  have hwp : 0 < Q.wt p := by
    by_contra h
    exact hp (by simp [System.pow, h])
  have aux_sym_5406 : Q.pow x p = x p ^ (Q.W / (Q.wt p).toNat) := by simp [System.pow, hwp]
  have he : Q.W / (Q.wt p).toNat ≤ s₂ := (Nat.div_le_self _ _).trans (by have := hQs.1; omega)
  have hL : L ≤ s₂ := by omega
  have hj : j ≤ s₂ := by omega
  have hsq : (s₂ + 1) ^ 2 ≤ G^[1] s₂ := (Nat.pow_le_pow_left (by omega) 2).trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 s₂))
  have h_step_16393 : ∀ a, aux_sym_9536 s X.τ a → aux_sym_9536 (G' s₂) X.τ (Q.pow x p ^ L * a ^ j * f) := by
    intro a ha
    have hw : ∀ l, aux_sym_9536 ((s₂ + 1) ^ 2) X.τ (![x p, a, f] l) := by
      intro l
      fin_cases l
      · exact aux_sym_10705 (by nlinarith) (hxs p)
      · exact aux_sym_10705 (by nlinarith) ha
      · exact aux_sym_10705 (by nlinarith) aux_sym_6822
    have hb := of_mvpoly_aeval_lem_8 X hR ![x p, a, f] hw
      (MvPolynomial.X 0 ^ (Q.W / (Q.wt p).toNat * L) * MvPolynomial.X 1 ^ j * MvPolynomial.X 2) (C 1)
      (aux_sym_6714 (by nlinarith) (aux_lem_8754 (aux_lem_8754 (mvpoly_lem_247 0 _) (mvpoly_lem_247 1 j)) (mvpoly_lem_226 2)))
      (mvpoly_lem_75 _) (by simp) (y := Q.pow x p ^ L * a ^ j * f) (by simp [aux_sym_5406, pow_mul])
    exact aux_sym_10705 (aux_le_lem_6217 h_step_51950 (show G ((s₂ + 1) ^ 2) ≤ G^[2] s₂ from hG.1 hsq) (by norm_num)) hb
  have aux_sym_989 : ∀ a : X.K, a ≠ 0 → Q.pow x p ^ L * a ^ j * f ≠ 0 := fun a ha0 =>
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp) (pow_ne_zero _ ha0)) aux_sym_706
  have aux_sym_5417 : ∀ (aux_sym_7835 : AbsoluteValue E ℝ) (w : aux_sym_9762 E), (∀ y, aux_sym_7835 y ≤ 1 → w.norm y ≤ 1) →
      ∃ a, aux_sym_9536 s X.τ a ∧ Q.AuxNs4698 (z.val ∘ x) aux_sym_7835 (z.val a) ∧
        X.aux_sym_6738 X.AuxNs4408 z.val w (G' s₂) m (Q.pow x p ^ L * a ^ j * f) := by
    intro aux_sym_7835 w hw
    obtain ⟨a, r, c, ha0, aux_sym_10975, hcs, h_step_6976, hc, hbelow, aux_sym_5578, h_step_45611, hroots⟩ :=
      h_step_49886 s n Q X x ℝ (fun y => aux_sym_7835 (z.val y)) hQ h_step_41950
    have ham : a ∈ z.A := hmem (k := 0) h_step_54928 (by norm_num) aux_sym_10975
    have h_step_38161 : a⁻¹ ∈ z.A := hmem h_step_22058 (by norm_num) (aux_lem_26811 X hA aux_sym_10975)
    have h_step_4997 : z.val a ≠ 0 := (aux_sym_63 z ham h_step_38161 ha0).2
    have aux_sym_7610 : ∀ i, c i ∈ z.A := fun i => hmem (k := 0) h_step_54928 (by norm_num) (hcs.2 i)
    have h_step_12898 : ∀ i, (c i)⁻¹ ∈ z.A := fun i => hmem h_step_22058 (by norm_num) (aux_lem_26811 X hA (hcs.2 i))
    have h_step_1911 : ∀ i, a / c i ∈ z.A := fun i => hmem h_step_22058 (by norm_num) (h_step_6976.2 i)
    have h_step_36113 : ∀ i, z.val (a / c i) = z.val a / z.val (c i) := by
      intro i
      have hvc := (aux_sym_63 z (aux_sym_7610 i) (h_step_12898 i) (hc i).1).2
      rw [eq_div_iff hvc, ← aux_lem_585 z (h_step_1911 i) (aux_sym_7610 i), div_mul_cancel₀ _ (hc i).1]
    refine ⟨a, aux_sym_10975, ⟨h_step_4997, (aux_sym_5578.1, z.val ∘ aux_sym_5578.2), by rw [h_step_39156]; exact ⟨aux_sym_5578, h_step_45611, rfl⟩, ?_⟩, aux_sym_989 a ha0,
      h_step_16393 a aux_sym_10975, r, fun i => a / c i, ⟨h_step_6976.1.trans (aux_le_lem_6217 h_step_51950 h_step_22058 (by norm_num)),
        fun i => aux_sym_10705 (aux_le_lem_6217 h_step_51950 h_step_22058 (by norm_num)) (h_step_6976.2 i)⟩, ?_,
      (h_step_6888 p a ha0 hp (aux_sym_10705 (aux_lt_lem_966 hG s).le aux_sym_10975)).1 r (fun i => a / c i) h_step_6976 hbelow⟩
    · intro q hq
      rcases hroots q hq with h0 | ⟨a', h_step_16682, h_step_40422, h_step_40653⟩
      · simp only [Function.comp_apply, h0, aux_sym_290, map_zero]
        exact AbsoluteValue.nonneg _ _
      · have h_step_38082 : a' ∈ z.A := hmem (k := 0) h_step_54928 (by norm_num) h_step_16682
        obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (hQ.weights.2.2 q hq).le
        rw [hk] at h_step_40422 ⊢
        show aux_sym_7835 (z.val (aux_sym_5578.2 q)) ≤ _
        rw [← h_step_40422, zpow_natCast, zpow_natCast, aux_lem_531 z h_step_38082, map_pow, map_pow]
        exact pow_le_pow_left₀ (AbsoluteValue.nonneg _ _) h_step_40653 _
    · intro i
      apply hw
      rw [h_step_36113 i, map_div₀]
      exact div_le_one_of_le₀ (hc i).2 (AbsoluteValue.nonneg _ _)
  have hreg : ∀ v : FinitePlace E, Q.AuxNs6688 F (z.val ∘ x) v → ∃ a, aux_sym_9536 s X.τ a ∧
      Q.AuxNs4698 (z.val ∘ x) v.1 (z.val a) ∧ X.auxDef_6210 z F v (G' s₂) m (Q.pow x p ^ L * a ^ j * f) := by
    intro v aux_sym_6589
    obtain ⟨aux_sym_529, aux_sym_6080, q, hq, h_step_50983, h_step_52168⟩ := aux_sym_6589
    rw [h_step_39156] at aux_sym_6080
    obtain ⟨aux_sym_5578, h_step_45611, rfl⟩ := aux_sym_6080
    obtain ⟨⟨h_step_38299, h_step_35920⟩, hroots⟩ := h_step_50592 aux_sym_5578 h_step_45611
    obtain ⟨a, aux_sym_10975, hae⟩ := hroots q hq
    have hwq : 0 < Q.wt q := hQ.weights.2.2 q hq
    have h_step_7558 : z.val (aux_sym_5578.2 q) ≠ 0 := h_step_50983
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [zero_zpow _ hwq.ne', eq_comm] at hae
      exact h_step_7558 (by rw [hae, aux_sym_290])
    have ham : a ∈ z.A := hmem (k := 0) h_step_54928 (by norm_num) aux_sym_10975
    have h_step_38161 : a⁻¹ ∈ z.A := hmem h_step_22058 (by norm_num) (aux_lem_26811 X hA aux_sym_10975)
    have h_step_4997 : z.val a ≠ 0 := (aux_sym_63 z ham h_step_38161 ha0).2
    have h_step_15118 : ∀ i, aux_sym_5578.2 i ∈ z.A := fun i => hmem (k := 0) h_step_54928 (by norm_num) (h_step_35920 i)
    have hxm : ∀ i, x i ∈ z.A := fun i => hmem (k := 0) h_step_54928 (by norm_num) (hxs i)
    have h_step_44479 : z.val a ^ Q.wt q = z.val (aux_sym_5578.2 q) := by
      rw [← (aux_eq_lem_201 z ham h_step_38161 ha0 _).2, hae]
    obtain ⟨hint, ⟨l, hl⟩, h_step_44515⟩ := h_step_52168 (z.val a) h_step_44479
    have aux_sym_2965 : ∀ i, (Q.aux_sym_226 a⁻¹ aux_sym_5578.2 i) ∈ z.A ∧ z.val (Q.aux_sym_226 a⁻¹ aux_sym_5578.2 i) = Q.aux_sym_226 (z.val a)⁻¹ (z.val ∘ aux_sym_5578.2) i :=
      aux_eq_lem_4565 Q z ham h_step_38161 ha0 h_step_15118
    have hsx : ∀ i, (Q.aux_sym_226 a⁻¹ x i) ∈ z.A ∧ z.val (Q.aux_sym_226 a⁻¹ x i) = Q.aux_sym_226 (z.val a)⁻¹ (z.val ∘ x) i :=
      aux_eq_lem_4565 Q z ham h_step_38161 ha0 hxm
    have hvs : z.val ∘ Q.aux_sym_226 a⁻¹ aux_sym_5578.2 = Q.aux_sym_226 (z.val a)⁻¹ (z.val ∘ aux_sym_5578.2) := funext fun i => (aux_sym_2965 i).2
    obtain ⟨hdm, h_step_37899⟩ := aux_sym_10227 z (Q.aux_sym_226 a⁻¹ aux_sym_5578.2) (fun i => (aux_sym_2965 i).1) (Q.δ aux_sym_5578.1 l)
    rw [hvs] at h_step_37899
    have aux_sym_6653 : aeval (Q.aux_sym_226 a⁻¹ aux_sym_5578.2) (Q.δ aux_sym_5578.1 l) ≠ 0 := by
      intro h
      have : v (z.val (aeval (Q.aux_sym_226 a⁻¹ aux_sym_5578.2) (Q.δ aux_sym_5578.1 l))) = 1 := by rw [h_step_37899]; exact hl
      rw [h, aux_sym_290, map_zero] at this
      exact zero_ne_one this
    have hWs : ∀ i, (Q.wt i).natAbs ≤ s := by
      intro i
      by_cases h : Q.wt i = 0
      · simp [h]
      · have hd : (Q.wt i).natAbs ∣ Q.W := by
          simpa using Int.natAbs_dvd_natAbs.mpr (hQ.weights.2.1 i h)
        exact (Nat.le_of_dvd hQ.weights.1 hd).trans (by have := hQs.1; omega)
    have aux_sym_3318 : ∀ (u : Fin Q.N → X.K), (∀ i, aux_sym_9536 s X.τ (u i)) → ∀ i,
        aux_sym_9536 (G (s + 1)) X.τ (Q.aux_sym_226 a⁻¹ u i) := by
      intro u hu i
      have h := aux_lem_12022 X hR (aux_sym_10705 (Nat.le_succ s) aux_sym_10975) (aux_sym_10705 (Nat.le_succ s) (hu i))
        ha0 (-Q.wt i) (by simpa using hWs i)
      simpa [System.aux_sym_226, inv_zpow'] using h
    have hd := of_mvpoly_aeval_lem_8 X hR (Q.aux_sym_226 a⁻¹ aux_sym_5578.2) (aux_sym_3318 _ h_step_35920) (Q.δ aux_sym_5578.1 l) (C 1)
      (aux_sym_6714 ((Nat.le_succ s).trans (aux_lt_lem_966 hG _).le) ((hQs.2 l).2 aux_sym_5578.1).2) (mvpoly_lem_75 _) (by simp)
      (y := aeval (Q.aux_sym_226 a⁻¹ aux_sym_5578.2) (Q.δ aux_sym_5578.1 l)) (by simp)
    have hdi := aux_lem_26811 X hA hd
    have h1 : s + 1 ≤ G^[1] s₂ := by have := aux_lt_lem_966 hG s₂; simp; omega
    have h_step_21305 : ∀ k ≤ 3, G^[k] (s + 1) ≤ G^[4] s₂ := fun k hk =>
      (aux_le_lem_4163 hG hk le_rfl).trans (show G^[3] (s + 1) ≤ G^[4] s₂ from hG.1.iterate 3 h1)
    have hdim : (aeval (Q.aux_sym_226 a⁻¹ aux_sym_5578.2) (Q.δ aux_sym_5578.1 l))⁻¹ ∈ z.A := hmem (h_step_21305 3 le_rfl) (by norm_num) hdi
    have aux_sym_4670 : ∀ k ≤ 3, G^[k] (s + 1) ≤ G' s₂ := fun k hk => aux_le_lem_6217 h_step_51950 (h_step_21305 k hk) (by norm_num)
    obtain ⟨Y, ι, x', z', b', hch, h_step_41195, h_step_25460, h_step_55352⟩ :=
      (h_step_6888 p a ha0 hp (aux_sym_10705 (aux_lt_lem_966 hG s).le aux_sym_10975)).2 aux_sym_5578 h_step_45611 l aux_sym_6653
    obtain ⟨h_step_29995, -, -, h_step_9515, h_step_21231, -⟩ := hch
    have aux_sym_5060 := ((hML n X).1 Y ι h_step_29995).2.2.1
    have h_step_47499 : ∀ {g : ℕ} {y : Y.K} {y' : X.K}, ι y = y' → aux_sym_9536 g X.τ y' → aux_sym_9536 g Y.τ y :=
      fun h hy => (aux_sym_5060 _ _).1 (h ▸ hy)
    have h_step_2056 : ∀ i, ι (x' i) = Q.aux_sym_226 a⁻¹ x i := fun i => congrFun h_step_9515 i
    have h_step_25067 : ∀ i, ι (z' i) = Q.aux_sym_226 a⁻¹ aux_sym_5578.2 i := fun i => congrFun h_step_21231 i
    have h_step_42111 : ι (aeval z' (Q.δ aux_sym_5578.1 l))⁻¹ = (aeval (Q.aux_sym_226 a⁻¹ aux_sym_5578.2) (Q.δ aux_sym_5578.1 l))⁻¹ := by
      rw [map_inv₀, aeval_of_mvpoly_lem_11, h_step_21231]
    have h_step_41074 : Q.N + Q.N ≤ G' s₂ := by
      have := hQs.1
      have := aux_sym_4670 0 (by norm_num)
      simp at this
      omega
    refine ⟨a, aux_sym_10975, ⟨h_step_4997, (aux_sym_5578.1, z.val ∘ aux_sym_5578.2), by rw [h_step_39156]; exact ⟨aux_sym_5578, h_step_45611, rfl⟩, ?_⟩, Y, ι, Q.N + Q.N,
      Fin.append x' z', b', h_step_29995, ⟨h_step_41074, ?_⟩, h_step_41195, ?_, h_step_25460, ?_, h_step_47499 h_step_25460 (h_step_16393 a aux_sym_10975), Q.N + 1,
      Fin.cons (aeval z' (Q.δ aux_sym_5578.1 l))⁻¹ z', ⟨by have := aux_sym_4670 0 (by norm_num); simp at this; omega, ?_⟩, ?_, h_step_55352⟩
    · intro p' _
      have h := hint p'
      change v (Q.aux_sym_226 (z.val a)⁻¹ (z.val ∘ aux_sym_5578.2) p') ≤ 1 at h
      change v (z.val (aux_sym_5578.2 p')) ≤ v (z.val a ^ Q.wt p')
      have hpos : 0 < v (z.val a ^ Q.wt p') := (AbsoluteValue.pos_iff _).2 (zpow_ne_zero _ h_step_4997)
      simp only [System.aux_sym_226, Function.comp_apply, inv_zpow', map_mul, zpow_neg, map_inv₀] at h
      rwa [inv_mul_le_iff₀ hpos, mul_one] at h
    · intro i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [Fin.append_left]
        exact h_step_47499 (h_step_2056 i) (aux_sym_10705 (aux_sym_4670 1 (by norm_num)) (aux_sym_3318 x hxs i))
      · rw [Fin.append_right]
        exact h_step_47499 (h_step_25067 i) (aux_sym_10705 (aux_sym_4670 1 (by norm_num)) (aux_sym_3318 aux_sym_5578.2 h_step_35920 i))
    · convert h_step_44515 using 3
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp only [Function.comp_apply, Fin.append_left, h_step_2056, (hsx i).2]
      · simp only [Function.comp_apply, Fin.append_right, h_step_25067, (aux_sym_2965 i).2]
    · intro h
      exact aux_sym_989 a ha0 (by rw [← h_step_25460, h, map_zero])
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · rw [Fin.cons_zero]
        exact h_step_47499 h_step_42111 (aux_sym_10705 (aux_sym_4670 3 le_rfl) hdi)
      · rw [Fin.cons_succ]
        exact h_step_47499 (h_step_25067 i) (aux_sym_10705 (aux_sym_4670 1 (by norm_num)) (aux_sym_3318 aux_sym_5578.2 h_step_35920 i))
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · change v (z.val (ι ((Fin.cons (aeval z' (Q.δ aux_sym_5578.1 l))⁻¹ z' : Fin (Q.N + 1) → Y.K) 0))) ≤ 1
        rw [Fin.cons_zero, h_step_42111, (aux_sym_63 z hdm hdim aux_sym_6653).1, map_inv₀, h_step_37899, hl, inv_one]
      · change v (z.val (ι ((Fin.cons (aeval z' (Q.δ aux_sym_5578.1 l))⁻¹ z' : Fin (Q.N + 1) → Y.K) i.succ))) ≤ 1
        rw [Fin.cons_succ, h_step_25067, (aux_sym_2965 i).2]
        exact hint i
  refine ⟨fun v => aux_sym_5417 v.1 (.inl v) ?_, fun v => ⟨aux_sym_5417 v.1 (.inr v) (fun y hy => hy), hreg v⟩⟩
  intro y hy
  exact pow_le_one₀ (AbsoluteValue.nonneg _ _) hy

end aux_sym_5167.aux_sym_7962.Cone
