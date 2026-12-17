import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix17

section

open aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix NumberField IntermediateField

def AuxNs1056 {p g : ℕ} [Fact p.Prime] (ι : aux_sym_7787 →+* PadicAlgCl p) (y : auxDef_246 (Fin g) 9 →
    aux_sym_7787) : Prop :=
  ∀ a b : auxDef_246 (Fin g) 9, ∃ b' t, auxDef_12637 b' = auxDef_12637 b + 3 • t ∧ y b' ≠ 0 ∧
    ‖ι (y a)‖ ≤ ‖ι (y b')‖

def AuxNs234 {p g : ℕ} [Fact p.Prime] (ι : aux_sym_7787 →+* PadicAlgCl p) (θ : auxDef_12653 (Fin g) →
    aux_sym_7787) (a₀ : auxDef_12653 (Fin g)) : Prop :=
  θ a₀ ≠ 0 ∧ ∀ a, ‖ι (θ a)‖ ≤ ‖ι (θ a₀)‖ ∧ ∃ b, 3 • b ∈ auxDef_6338 (Fin g) ∧
    ‖ι (θ (a + b))‖ = ‖ι (θ a₀)‖

def auxDef_10164 {K : intermediateFieldDef_13} (A : SchemeStruct7 K) : Prop :=
  ∀ e g (F : AuxNs4899 A e g), ∃ k, ∃ X : aux_sym_280 g k _ _, F.AuxNs151 X

structure AuxNs5881.AuxStruct145 {g k m : ℕ} (c : AuxNs5881 g k m) (K : intermediateFieldDef_13) (δ : aux_sym_7787) :
    Prop where
  aux_sym_5199 : ∀ l, auxDef_12637 l = 0 → ∀ a b : auxDef_246 (Fin g) (16 * k),
    (∃ t, auxDef_12637 a = (16 * k / 9) • t) →
    (∃ t, auxDef_12637 b = (16 * k / 9) • t) →
      ringHomPrimeNormDef_3 δ (c.table l a) (c.table l '' {b' | ∃ t,
        auxDef_12637 b' = auxDef_12637 b + (16 * k / 3) • t})
  fixed : ∀ l, ∀ a ∈ c.classes, ∀ t,
    auxDef_12637 l = (16 * aux_sym_608 g k / 3) • (auxDef_12637 a + k • t) →
    ∀ i j, ringHomPrimeNormDef_5 K δ (c.value i l / c.value j l)

end AuxNs4304

end

section

open aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix

variable {L : intermediateFieldDef_80} [NumberField L] {e : auxDef_6726 →+* ℂ} {E : ℚ →
    auxDef_6726} {g p : ℕ} {X : MatrixRingHomComplexStruct2 L e E (Fin g)} [Fact p.Prime]
  {ι : auxDef_6726 →+* PadicAlgCl p} {a₀ : auxDef_12653 (Fin g)}

private theorem aux_le_lem_8525 {α : Type} {f : α → ℝ} (aux_sym_1305 : ∀ x, 0 ≤ f x) {a b c d u v : α}
    {A B C D U V : ℝ}
    (h : f a ≤ A ∧ f b ≤ B ∧ f c ≤ C ∧ f d ≤ D ∧ f u ≤ U ∧ f v ≤ V) :
    f a * f b * f c * f d * f u * f v ≤ A * B * C * D * U * V := by
  simpa only [Fin.prod_univ_six, cons_val] using Finset.prod_le_prod₀ (s := .univ) (f := fun i =>
    f (![a, b, c, d, u, v] i))
    (g := ![A, B, C, D, U, V]) (fun _ _ => aux_sym_1305 _) fun i _ => by fin_cases i <;> simp [h]

private theorem aux_mem_lem_142 {A : Type} [AddCommGroup A] {S : AddSubgroup A} {x y : A} (h : x ∈ S)
    (e : y = x) : y ∈ S :=
  e ▸ h

section Size
variable {n : Type} [Fintype n] {f : auxDef_12653 n → ℝ} {m : ℝ} {t : auxDef_12653 n} (aux_sym_1305 : ∀ a,
    0 ≤ f a) (even : ∀ a, f (-a) = f a)
  (aux_sym_9317 : ∀ a b c d u v s, 3 • s = a + b + c + d + u + v → ∃ β ∈ comapDef_2 n 3,
    f a * f b * f c * f d * f u * f v ≤
    f (a - s + β) * f (b - s + β) * f (c - s + β) * f (d - s + β) * f (u - s + β) * f (v - s + β))
  (m0 : 0 < m)
include aux_sym_1305 even aux_sym_9317 m0

private theorem aux_le_lem_9474 (aux_sym_5201 : ∀ a, ∀ l ∈ auxDef_6338 n,
    f (a + l) = f a) (nine : ∀ b ∈ comapDef_2 n 9, f b ≤ m)
    (t₁ : t ∈ comapDef_2 n 9) (aux_sym_2424 : f (3 • t) = m) (a' : auxDef_12653 n) : f a' ≤ m := by
  have up : ∀ {x}, x ∈ comapDef_2 n 3 → x ∈ comapDef_2 n 9 :=
    fun h => aux_le_lem_5043 (by decide) h
  classical
  obtain ⟨N, aux_sym_3759, o⟩ := AuxNs3220.aux_ne_zero_lem_236 a'
  obtain ⟨a, a₁, a₂⟩ :=
    aux_le_lem_5288 (mul_ne_zero aux_sym_3759 (by decide : 9 ≠ 0)) aux_sym_5201
  refine (a₂ a' (aux_le_lem_5043 (dvd_mul_right _ _) o)).trans ?_
  obtain ⟨β, b₁, b₂⟩ := aux_sym_9317 a (-a) a a a (3 • t) (a + t) (by module)
  have w : ∀ {x}, x ∈ comapDef_2 n 9 → x ∈ comapDef_2 n (N * 9) :=
    fun h => aux_le_lem_5043 (dvd_mul_left _ _) h
  have e₁ : f (a - (a + t) + β) ≤ m := nine _ (by simpa using add_mem (neg_mem t₁) (up b₁))
  have e₂ := a₂ _ (add_mem (sub_mem (neg_mem a₁) (add_mem a₁ (w t₁))) (w (up b₁)))
  have e₃ := a₂ _ (add_mem (sub_mem (w (nsmul_mem t₁ 3)) (add_mem a₁ (w t₁))) (w (up b₁)))
  have p : 0 < f a := m0.trans_le (aux_sym_2424 ▸ a₂ _ (w (nsmul_mem t₁ 3)))
  rw [even, aux_sym_2424] at b₂
  have : f a * f a * f a * f a * f a * m ≤ m * f a * m * m * m * f a :=
    b₂.trans (aux_le_lem_8525 aux_sym_1305 ⟨e₁, e₂, e₁, e₁, e₁, e₃⟩)
  refine le_of_pow_le_pow_left₀ three_ne_zero m0.le (le_of_mul_le_mul_right (a := f a ^ 2 * m) ?_
    (by positivity))
  linarith

omit [Fintype n] in
private theorem aux_le_lem_9160 (le : ∀ a, f a ≤ m) (aux_sym_2424 : f (3 • t) = m) (a b : auxDef_12653 n)
    (o : f b = m) :
    ∃ β ∈ comapDef_2 n 3, f a ^ 2 ≤ f (a - (b + t) + β) * m := by
  obtain ⟨β, b₁, b₂⟩ := aux_sym_9317 a (-a) b b b (3 • t) (b + t) (by module)
  rw [even, o, aux_sym_2424] at b₂
  have : f a * f a * m * m * m * m ≤ f (a - (b + t) + β) * m * m * m * m * m :=
    b₂.trans (aux_le_lem_8525 aux_sym_1305 ⟨le_rfl, le _, le _, le _, le _, le _⟩)
  refine ⟨β, b₁, le_of_mul_le_mul_right (a := m ^ 4) ?_ (by positivity)⟩
  linarith

omit [Fintype n] in
private theorem aux_le_lem_66 (le : ∀ a, f a ≤ m) (top : ∀ b ∈ comapDef_2 n 9, ∃ c,
    c - b ∈ comapDef_2 n 3 ∧ f c = m) {a x : auxDef_12653 n}
    {N : ℝ} (aux_sym_4537 : ∀ y, y - a ∈ comapDef_2 n 9 → f y ≤ N) (hx : x ∈ comapDef_2 n 9) :
      f (3 • a + x) * m ^ 4 ≤ N ^ 5 := by
  have up : ∀ {x}, x ∈ comapDef_2 n 3 → x ∈ comapDef_2 n 9 :=
    fun h => aux_le_lem_5043 (by decide) h
  obtain ⟨c, c₁, c₂⟩ := top _ hx
  obtain ⟨y, y₁, y₂⟩ : ∃ y ∈ comapDef_2 n 9, 3 • y = c - x :=
    ⟨_, (aux_mem_lem_2251 three_ne_zero c₁ :), by module⟩
  obtain ⟨β, b₁, b₂⟩ := aux_sym_9317 (-(3 • a + x)) c c c (-c) (-c) (y - a) (by rw [smul_sub, y₂]; abel)
  have c₃ : c ∈ comapDef_2 n 9 := by simpa using add_mem (up c₁) hx
  have k : ∀ x ∈ comapDef_2 n 9, f (x - (y - a) + β) ≤ N := fun x h => aux_sym_4537 _
    (aux_mem_lem_142 (add_mem (sub_mem h y₁) (up b₁)) (by abel))
  have k₁ := k c c₃
  have k₂ := k _ (neg_mem c₃)
  rw [even, even, c₂] at b₂
  have : f (3 • a + x) * m * m * m * m * m ≤ m * N * N * N * N * N :=
    b₂.trans (aux_le_lem_8525 aux_sym_1305 ⟨le _, k₁, k₁, k₁, k₂, k₂⟩)
  refine le_of_mul_le_mul_right (a := m) ?_ m0
  linarith

private theorem aux_le_lem_4281 {j : ℕ} (aux_sym_5201 : ∀ a, ∀ l ∈ auxDef_6338 n, f (a + l) = f a)
    (low : ∀ a, ∃ x, 3 ^ j • x ∈ auxDef_6338 n ∧
      f (a + x) ≠ 0) (nine : ∀ b ∈ comapDef_2 n 9, f b ≤ m)
    (top : ∀ b ∈ comapDef_2 n 9, ∃ c, c - b ∈ comapDef_2 n 3 ∧
      f c = m) (a : auxDef_12653 n) :
    f a ≤ m ∧ ∃ b ∈ comapDef_2 n 3, f (a + b) = m := by
  obtain ⟨u, u₁, aux_sym_2424⟩ := top 0 (zero_mem _)
  obtain ⟨t, t₁, rfl⟩ : ∃ t ∈ comapDef_2 n 9, 3 • t = u :=
    ⟨_, (aux_mem_lem_2251 three_ne_zero
      (sub_zero u ▸ u₁ : u ∈ comapDef_2 n 3) :), by module⟩
  have le := aux_le_lem_9474 aux_sym_1305 even aux_sym_9317 m0 aux_sym_5201 nine t₁ aux_sym_2424
  have step := aux_le_lem_9160 aux_sym_1305 even aux_sym_9317 m0 le aux_sym_2424
  choose B B₁ B₂ using fun a => aux_le_lem_5288 (n := n) (by
    decide : 9 ≠ 0) (g := fun b => f (a + b))
    fun b l hl => by rw [← add_assoc, aux_sym_5201 _ l hl]
  have aux_sym_4537 : ∀ a x, x - a ∈ comapDef_2 n 9 → f x ≤ f (a + B a) :=
    fun a x h => by simpa using B₂ a _ h
  have triple := fun a => aux_le_lem_66 aux_sym_1305 even aux_sym_9317 m0 le top (aux_sym_4537 a) (B₁ (3 • a))
  have deep : ∀ i a, 3 ^ i • a ∈ auxDef_6338 n → m ≤ f (a + B a) := fun i => by
    induction i with
    | zero =>
      exact fun a h =>
        aux_sym_2424 ▸ aux_sym_4537 a _ (sub_mem (nsmul_mem t₁ 3) (aux_le_lem_5043 (one_dvd _) h))
    | succ i ih =>
      refine fun a h => le_of_pow_le_pow_left₀ (n := 5) (by decide) (aux_sym_1305 _) (le_trans ?_ (triple a))
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right (ih _ (by rwa [← mul_smul, ← pow_succ])) (by positivity)
  have pos : ∀ a, 0 < f (a + B a) := fun a => by
    obtain ⟨x, x₁, x₂⟩ := low a
    obtain ⟨β, b₁, b₂⟩ := step (a + x) _ ((le _).antisymm (deep j x x₁))
    refine (pos_of_mul_pos_left ((pow_pos ((aux_sym_1305 _).lt_of_ne' x₂) 2).trans_le b₂) m0.le).trans_le
      (aux_sym_4537 a _ ?_)
    exact aux_mem_lem_142 (sub_mem (aux_le_lem_5043 (by decide) b₁) (add_mem (B₁ x) t₁)) (by
      abel)
  have all : m ≤ f (a + B a) := by
    classical
    obtain ⟨N, aux_sym_3759, o⟩ := AuxNs3220.aux_ne_zero_lem_236 a
    obtain ⟨c, c₁, c₂⟩ :=
      aux_le_lem_5288 aux_sym_3759 (g := fun a => -f (a + B a)) fun a l hl => by
      have : l ∈ comapDef_2 n 9 := nsmul_mem hl 9
      exact congrArg _ ((aux_sym_4537 a _ (aux_mem_lem_142 (add_mem this (B₁ (a + l))) (by abel))).antisymm
        (aux_sym_4537 _ _ (aux_mem_lem_142 (sub_mem (B₁ a) this) (by abel))))
    simp only [neg_le_neg_iff] at c₂
    refine le_trans (le_of_pow_le_pow_left₀ four_ne_zero (aux_sym_1305 _) (le_of_mul_le_mul_left ?_ (pos c)))
      (c₂ a o)
    rw [← pow_succ']
    exact (mul_le_mul_of_nonneg_right (c₂ _ (nsmul_mem c₁ 3)) (by positivity)).trans (triple c)
  obtain ⟨c, c₁, c₂⟩ := top _ (sub_mem (B₁ a) t₁)
  obtain ⟨β, b₁, b₂⟩ := step (a + B a) c c₂
  rw [(le _).antisymm all, sq] at b₂
  refine ⟨le a, _, sub_mem b₁ c₁,
    (le _).antisymm ((le_of_mul_le_mul_right b₂ m0).trans_eq (congrArg f ?_))⟩
  abel

end Size

private theorem aux_iff_lem_1248 {b b' : auxDef_246 (Fin g) 9} :
    (∃ t, auxDef_12637 b' = auxDef_12637 b + 3 • t) ↔
      3 • (auxDef_8180 b' - auxDef_8180 b) ∈ auxDef_6338 (Fin g) := by
  have k : ∀ {x y : ℕ} {z : ℤ}, (x : ℤ) = y + 3 • z ↔ 3 • ((x : ℚ) / 9 - y / 9) = z :=
    fun {x y z} => by
    rw [← Int.cast_inj (α := ℚ), nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    constructor <;> intro <;> linarith
  simp only [aux_iff_lem_1884, Prod.ext_iff, funext_iff, auxDef_12637,
    auxDef_8180, auxDef_2182, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      Nat.cast_ofNat, k]

omit [NumberField L] in
theorem aux_iff_lem_902 (t : p ≠ 3) : (∃ a₀, AuxNs234 ι X.θ a₀) ↔ AuxNs1056 ι fun c =>
    X.θ (auxDef_8180 c) := by
  have h := of_ring_hom_lem_173 (X.aux_sym_7835.aux_sym_2332 3 (by decide)) ι
  have aux_sym_5201 : ∀ a, ∀ l ∈ auxDef_6338 (Fin g), ‖ι (X.θ (a + l))‖ = ‖ι (X.θ a)‖ := fun a l hl => by
    rw [h.aux_sym_5201 a l hl, norm_mul, norm_eq_lem_66 h, one_mul]
  have red : ∀ x, 9 • x ∈ auxDef_6338 (Fin g) → ∃ d : auxDef_246 (Fin g) 9,
    x - auxDef_8180 d ∈ auxDef_6338 (Fin g) ∧
    ‖ι (X.θ x)‖ = ‖ι (X.θ (auxDef_8180 d))‖ :=
    fun x o => (aux_mem_lem_1571 (by decide) o).imp fun d l => ⟨l, by
      rw [← aux_sym_5201 (auxDef_8180 d) _ l, add_sub_cancel]⟩
  constructor
  · rintro ⟨a₀, z, m⟩ a b
    obtain ⟨β, b₁, b₂⟩ := (m (auxDef_8180 b)).2
    obtain ⟨d, d₁, d₂⟩ :=
      red (auxDef_8180 b + β) (smul_add 9 _ β ▸ add_mem (aux_mem_lem_1873 (by
        decide) b) (aux_mem_lem_365 (by decide) b₁))
    rw [d₂] at b₂
    refine ⟨d, ?_⟩
    obtain ⟨s, hs⟩ := (aux_iff_lem_1248 (b := b) (b' := d)).2 (by
      convert sub_mem b₁ (nsmul_mem d₁ 3) using 1
      module)
    exact ⟨s, hs, fun o => z (by simpa [o] using b₂.symm), b₂ ▸ (m _).1⟩
  intro u
  obtain ⟨c, hc⟩ :=
    Finite.exists_max fun c : auxDef_246 (Fin g) 9 => ‖ι (X.θ (auxDef_8180 c))‖
  obtain ⟨d, -, -, d₀, -⟩ := u c c
  have m0 : 0 < ‖ι (X.θ (auxDef_8180 c))‖ :=
    (norm_pos_iff.2 ((_root_.map_ne_zero ι).2 d₀)).trans_le (hc d)
  obtain ⟨j, C, hj⟩ := of_ring_hom_complex_lem_37 X.aux_sym_5355.sg (r := 3) (by decide) e X.aux_sym_5355.aux_sym_5344 ι
  refine ⟨auxDef_8180 c, fun z => by
    simp [z] at m0, aux_le_lem_4281 (f := fun a => ‖ι (X.θ a)‖) (j := j)
    (fun _ => norm_nonneg _) (fun a => congrArg _ (h.even a)) (fun a b c d u v s o => ?_) m0 aux_sym_5201
    (fun a => (hj a 0 (by simp)).imp fun _ o => ⟨o.1, norm_ne_zero_iff.2 o.2.1⟩)
    (fun b o => (red b o).elim fun d l => l.2.trans_le (hc d)) fun b o => ?_⟩
  · have := norm_sum_le_of_card_lem h three_ne_zero
      (norm_eq_of_prime_lem_2 fun d =>
      t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).1 d))
      (Fintype.card_fin 6) ![a, b, c, d, u, v]
    simp only [Fin.prod_univ_six, Fin.sum_univ_six, cons_val, ← o] at this
    rwa [show ((3 : ℕ) : ℚ)⁻¹ • 3 • s = s by module] at this
  · obtain ⟨d, d₁, -⟩ := red b o
    obtain ⟨d', s, hs, -, l⟩ := u c d
    refine ⟨auxDef_8180 d', ?_, (hc d').antisymm l⟩
    change 3 • _ ∈ auxDef_6338 _
    convert sub_mem (aux_iff_lem_1248.1 ⟨s, hs⟩) (nsmul_mem d₁ 3) using 1
    module

end AuxNs4304

end

section

open aux_sym_4781.AuxNs3047 aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix

variable {L : intermediateFieldDef_80} [NumberField L] {e : auxDef_6726 →+* ℂ} {E : ℚ →
    auxDef_6726} {g p : ℕ} {X : MatrixRingHomComplexStruct2 L e E (Fin g)} [Fact p.Prime]
  {ι : auxDef_6726 →+* PadicAlgCl p} {a₀ : auxDef_12653 (Fin g)}

omit [NumberField L] in
theorem AuxNs234.aux_lem_190 (h : AuxNs234 ι X.θ a₀) (t : p ≠ 3) {a a' : auxDef_12653 (Fin g)} {N : ℕ}
    (n : ¬ p ∣ N)
    (o : N • (a - a') ∈ auxDef_6338 _) {κ : auxDef_6726} (k : ∀ b,
      ‖ι (auxDef_12635 9 E X.θ a b - κ * auxDef_12635 9 E X.θ a' b)‖ < ‖ι (X.θ a₀)‖) :
    a - a' ∈ auxDef_6338 _ := by
  obtain ⟨R, F, _, _, _, ρ, -, hR, hρ, -⟩ := ring_hom_subring_iff_of_prime_lem ι
  have m₀ := h.1
  have pos : 0 < ‖ι (X.θ a₀)‖ := norm_pos_iff.2 ((_root_.map_ne_zero ι).2 m₀)
  let w (s : ℚ) : R :=
    ⟨E s, (hR _).2 (AuxNs3220.norm_eq_lem_95 (AuxNs3220.of_ring_hom_complex_lem_39 X.aux_sym_5355) s).le⟩
  let ϑ (c : auxDef_12653 (Fin g)) : R := ⟨X.θ c / X.θ a₀, (hR _).2 (by
    rw [map_div₀, norm_div]
    exact div_le_one_of_le₀ (h.2 c).1 pos.le)⟩
  have hθ (c) : X.θ c = X.θ a₀ * ϑ c := (mul_div_cancel₀ _ m₀).symm
  have aux_sym_2332 : AuxNs2352 3 (fun s => ρ (w s)) fun c => ρ (ϑ c) :=
    AuxNs2352.aux_lem_51 (f := R.subtype) R.subtype_injective ρ m₀ (by
      have := X.aux_sym_7835.aux_sym_2332 3 (by decide)
      rwa [funext hθ] at this)
  have three : ((3 : ℕ) : F) ≠ 0 := fun q =>
    t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).1 ((CharP.cast_eq_zero_iff F p 3).1 q))
  have supp : auxDef_5806 3 fun c => ρ (ϑ c) :=
    fun c => (h.2 c).2.imp fun b hb => ⟨hb.1, fun q => by
    have := (hρ _).1 q
    rw [map_div₀, norm_div, hb.2, div_self pos.ne'] at this
    exact lt_irrefl _ this⟩
  have prim : auxDef_13039 fun s => ρ (w s) := fun m hm => by
    have m0 : m ≠ 0 := by
      rintro rfl
      simp at hm
    have : NeZero (m : F) := ⟨hm⟩
    have root : IsPrimitiveRoot (w (2 / m)) m := by
      refine IsPrimitiveRoot.of_map_of_injective (f := e.comp R.subtype) ?_
        (e.injective.comp Subtype.val_injective)
      convert Complex.isPrimitiveRoot_exp m m0 using 1
      change e (E _) = _
      rw [X.aux_sym_5355.ex, complexExpDef_7]
      congr 1
      push_cast
      ring
    rw [← Polynomial.isRoot_cyclotomic_iff, ← Polynomial.map_cyclotomic m ρ]
    exact (root.isRoot_cyclotomic (Nat.pos_of_ne_zero m0)).map
  obtain ⟨x, v, v'⟩ : ∃ x : auxDef_12653 (Fin g) → auxDef_246 (Fin g) 9 → R,
      (∀ c b, auxDef_12635 9 (fun s => ρ (w s)) (fun c => ρ (ϑ c)) c b = ρ (x c b)) ∧ ∀ c b,
        auxDef_12635 9 E X.θ c b = X.θ a₀ * x c b :=
    ⟨fun c b => w (auxDef_2073 (auxDef_8180 b) (9 • c)) * ϑ (9 • c + auxDef_8180 b),
      fun c b => (map_mul ρ _ _).symm, fun c b => by
      rw [auxDef_12635, hθ (9 • c + auxDef_8180 b), mul_left_comm, MulMemClass.coe_mul]⟩
  have aux_sym_3679 (b) : ‖ι (x a b - κ * x a' b)‖ < 1 := by
    have := k b
    rwa [v', v', mul_left_comm, ← mul_sub, map_mul, norm_mul, mul_lt_iff_lt_one_right pos] at this
  have law : MvpolyEvalProdStruct 3 (auxDef_12635 9 (fun s => ρ (w s)) fun c => ρ (ϑ c)) :=
    aux_lem_23202 aux_sym_2332 (by decide) three supp
  have κ₁ : κ ∈ R := by
    obtain ⟨b, hb⟩ := Function.ne_iff.1 (law.ne a')
    rw [v] at hb
    have := (hR _).1 (R.sub_mem (x a b).2 ((hR _).2 (aux_sym_3679 b).le))
    rw [sub_sub_cancel, map_mul, norm_mul] at this
    exact (hR _).2 ((le_mul_of_one_le_right (norm_nonneg _) (not_lt.1 (mt (hρ _).2 hb))).trans this)
  obtain ⟨d, hd⟩ := aux_eq_lem_3419 law (a := a) (a' :=
    a') (c := ρ ⟨κ, κ₁⟩) (funext fun b => by
    rw [Pi.smul_apply, v, v, smul_eq_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
    exact (hρ _).2 (aux_sym_3679 b)) (-a')
  rw [add_neg_cancel, ← sub_eq_add_neg] at hd
  exact mem_of_prime_lem_9 aux_sym_2332 Nat.prime_three three supp prim
    (mt (CharP.cast_eq_zero_iff F p N).1 n) o hd

private theorem aux_eq_lem_12544 {τ : auxDef_8156 L} (f : auxDef_13098 X.Φ τ (2 * 9 ^ 2))
    {a a' : auxDef_12653 (Fin g)} (u : X.Φ τ a = a') :
    ∃ c : auxDef_6726, ∀ b, τ.1 (auxDef_12635 9 E X.θ a b) = c * auxDef_12635 9 E X.θ a' b := by
  have h := X.aux_sym_7835.aux_sym_2332 2 le_rfl
  have nine : (9 : ℕ) ≠ 0 := by decide
  obtain ⟨m, m₀, hm⟩ := AuxNs3220.aux_ne_zero_lem_424 a
  obtain ⟨U, u₁, aux_sym_2424, u₃⟩ := aux_eq_lem_10549 X.aux_sym_7835 τ (N := 2 * 9 ^ 2 * m) (by
    positivity)
  have ha : (2 * 9 ^ 2 * m) • a ∈ auxDef_6338 _ :=
    aux_mem_lem_365 (dvd_mul_left _ _) hm
  have w := aux_lem_3981 h nine a' (QuotientAddGroup.eq_iff_sub_mem.1
    ((aux_sym_2424 a ha).symm.trans u))
  rw [add_sub_cancel] at w
  refine ⟨_, fun b => Eq.trans ?_ (congrFun w b)⟩
  have hb := aux_mem_lem_1873 nine b
  obtain ⟨y, y₁, y₂, y₃⟩ := eq_of_linear_map_lem_13 h nine (u₃ _ (dvd_mul_right _ _) f) hb
  replace hb : (2 * 9 ^ 2 * m) • auxDef_8180 b ∈ auxDef_6338 _ :=
    aux_mem_lem_365 ⟨18 * m, by ring⟩ hb
  replace ha : (2 * 9 ^ 2 * m) • 9 • a ∈ auxDef_6338 _ :=
    smul_comm 9 (2 * 9 ^ 2 * m) a ▸ nsmul_mem ha 9
  rw [auxDef_12635, auxDef_12635, map_mul, (u₁.2 _ hb).2 _ ha, (u₁.2 _ (by
    rw [smul_add]; exact add_mem ha hb)).1, map_add, map_nsmul,
    y₂, ← add_assoc, h.aux_sym_5201 _ _ y₁, ← mul_assoc, ← h.add,
      ← mul_one (E (auxDef_2073 (auxDef_8180 b) _)), ← y₃, ← h.add]
  congr 2
  simp only [aux_eq_lem_12395, map_add, LinearMap.add_apply]
  linear_combination aux_eq_lem_4472 y (9 • U a)

theorem AuxNs234.aux_decl_496 (h : AuxNs234 ι X.θ a₀) (t : p ≠ 3) {τ : auxDef_8156 L}
    (f : ringHomPrimeNormDef_2 ι 1 τ.1) (fx : auxDef_13098 X.Φ τ 162)
    {N : ℕ} (n : ¬ p ∣ N) : auxDef_13098 X.Φ τ N := by
  intro y o
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨a', q⟩ := QuotientAddGroup.mk_surjective (X.Φ τ a)
  obtain ⟨c, hc⟩ := aux_eq_lem_12544 fx q.symm
  have pos : 0 < ‖ι (X.θ a₀)‖ := norm_pos_iff.2 ((_root_.map_ne_zero ι).2 h.1)
  refine q.symm.trans (QuotientAddGroup.eq_iff_sub_mem.2
    (h.aux_lem_190 t n (κ := c * X.θ a₀ / τ.1 (X.θ a₀))
    ((QuotientAddGroup.eq_zero_iff _).1 ?_) fun b => ?_)).symm
  · rw [QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_sub, q, smul_sub, ← map_nsmul, o, map_zero,
      sub_zero]
  have := f (auxDef_12635 9 E X.θ a b / X.θ a₀) (by
    rw [map_div₀, norm_div, auxDef_12635, map_mul, norm_mul,
      AuxNs3220.norm_eq_lem_95 (AuxNs3220.of_ring_hom_complex_lem_39 X.aux_sym_5355), one_mul]
    exact div_le_one_of_le₀ (h.2 _).1 pos.le)
  rw [← mul_lt_iff_lt_one_right pos, ← norm_neg (ι (_ - _)), ← norm_mul, ← map_neg, ← map_mul,
    map_div₀ τ.1, hc] at this
  convert this using 3
  have := h.1
  field_simp
  ring

omit [NumberField L] in
private theorem aux_lem_17683 {τ : auxDef_8156 L} {A : ℕ} (hA : A ≠ 0)
    (h₁ : auxDef_13098 X.Φ τ A)
    (h₂ : ∀ j, auxDef_13098 X.Φ τ (3 ^ j)) (j : ℕ) : auxDef_13098 X.Φ τ (A * 3 ^ j) := by
  intro D h
  obtain ⟨k, c, hc, d, hd⟩ := coprime_exists_lem (r := 3) A hA
  obtain ⟨x, y, u⟩ := Nat.isCoprime_iff_coprime.2 (hc.pow_right (k + j))
  have split : D = x • c • D + y • 3 ^ (k + j) • D := by
    rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, u, one_smul]
  rw [split, map_add, map_zsmul, map_zsmul, h₂ (k + j) (c • D) (by
    rw [smul_smul, show 3 ^ (k + j) * c = d * (A * 3 ^ j) by
      rw [pow_add]; linear_combination 3 ^ j * hd, mul_smul, h, smul_zero]), h₁ _ (by
    rw [smul_smul, show A * 3 ^ (k + j) = 3 ^ k * (A * 3 ^ j) by ring, mul_smul, h, smul_zero])]

theorem aux_lem_28653 (t : p ≠ 3) (u : ∀ τ : auxDef_8156 L, ringHomPrimeNormDef_2 ι 1 τ.1 → ∀ j,
    auxDef_13098 X.Φ τ (3 ^ j)) :
    ∃ a₀, 3 • a₀ ∈ auxDef_6338 _ ∧ AuxNs234 ι X.θ a₀ := by
  obtain ⟨a₀, z₀, aux_sym_4537⟩ :=
    (of_ring_hom_lem_173 (X.aux_sym_7835.aux_sym_2332 3 (by decide)) ι).norm_ne_zero_lem_14 (by
      decide)
    (norm_eq_of_prime_lem_2 fun d =>
      t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).1 d))
    (of_ring_hom_complex_lem_37 X.aux_sym_5355.sg (by decide) e X.aux_sym_5355.aux_sym_5344 ι) fun N N₀ => by
      obtain ⟨K, _, le, hK⟩ := number_field_le_lem_6 X.aux_sym_7835 (A := 2 * N ^ 2) (by positivity)
      obtain ⟨ρ, ρ₁, hρ⟩ := norm_ne_zero_of_number_field_ring_hom_lem ι K
      refine ⟨ρ, ρ₁, fun a j ha => ?_⟩
      obtain ⟨w, hw⟩ := aux_sym_9762.aux_lem_33393 K p ι (X.θ a) fun σ hσ =>
        aux_eq_lem_10291 X.aux_sym_7835 (g := aux_decl_105 le σ) (m := N * 3 ^ j) (by
          positivity) (by
          rw [show 2 * (N * 3 ^ j) ^ 2 = 2 * N ^ 2 * 3 ^ (2 * j) by ring]
          exact aux_lem_17683 (by positivity) (hK σ) (u _ hσ) _) ha
      by_cases w₀ : w = 0
      · left
        simpa [w₀] using hw
      · exact Or.inr (hw ▸ hρ w w₀)
  obtain ⟨b, b₁, b₂⟩ := (aux_sym_4537 0).2
  rw [zero_add] at b₂
  refine ⟨b, b₁, fun d => z₀ (norm_eq_zero.1 (by rw [← b₂, d, map_zero, norm_zero])), ?_⟩
  rwa [b₂]

end AuxNs4304

end
