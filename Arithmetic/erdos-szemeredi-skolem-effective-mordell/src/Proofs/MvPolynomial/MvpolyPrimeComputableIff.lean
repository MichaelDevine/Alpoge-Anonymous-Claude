module
public import Proofs.MvPolynomial.MvpolyPolyPrime
public import Mathlib.Computability.Partrec

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs3439

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial AuxNs60

theorem aux_iff_lem_772 (𝒞 : Cone) (g e b : ℕ) :
    𝒞.mvpolyPolyPrimeDef g e b ↔ ∃ p₁, 𝒞.mvpolyPolyPrimeDef_7 g e b p₁ :=
  ⟨fun ⟨root, q, p₁, h⟩ => ⟨p₁, root, q, h⟩, fun ⟨p₁, root, q, h⟩ => ⟨root, q, p₁, h⟩⟩

theorem aux_lem_11294 {𝒞 : Cone} {g e b p₁ p₂ : ℕ} (hp : p₁ ≤ p₂)
    (h : 𝒞.mvpolyPolyPrimeDef_7 g e b p₁) : 𝒞.mvpolyPolyPrimeDef_7 g e b p₂ := by
  obtain ⟨root, q, h₁, h₂, h₃, h₄⟩ := h
  exact ⟨root, q, h₁, h₂, h₃, fun p _ hp' => h₄ p (hp.trans_lt hp')⟩

theorem aux_lem_31401 {𝒞 : Cone} {g e b : ℕ} {p₁ p₂ : ℕ → ℕ} (hp : ∀ d, p₁ d ≤ p₂ d)
    (h : 𝒞.wittMvpolyPrimeDef_17 g e b p₁) : 𝒞.wittMvpolyPrimeDef_17 g e b p₂ :=
  fun d p _ hp' => h d p ((hp d).trans_lt hp')

theorem aux_lem_32750 {𝒞 : Cone} {c c' : ℕ} (hc : c ≤ c') (h : 𝒞.mvpolyPolyEvalDef_13 c) :
    𝒞.mvpolyPolyEvalDef_13 c' := by
  obtain ⟨q, hq, hsum⟩ := h
  exact ⟨q, hq, hsum.trans hc⟩

theorem aux_exists_lem_375 (𝒞 : Cone) : ∃ c, 𝒞.mvpolyPolyEvalDef_13 c := by
  choose q hq using 𝒞.integral
  exact ⟨_, q, fun y _ => hq y, le_rfl⟩

theorem aux_lem_10310 {𝒞 : Cone} {s : ℕ} (h : 𝒞.AuxNs597 s) :
    𝒞.mvpolyPolyEvalDef_13 (s * s) := by
  obtain ⟨-, q, -, -, -, hq, -, hη, -⟩ := h
  refine ⟨q, fun y _ => ⟨(hq y).1, (hq y).2.1⟩, ?_⟩
  refine (Finset.sum_le_card_nsmul _ _ s fun y _ => (hq y).2.2.1).trans ?_
  exact Nat.mul_le_mul_right s ((Finset.card_le_univ _).trans hη)

theorem aux_le_lem_4325 {p₁ p₂ b b' c c' : ℕ} (hp : p₁ ≤ p₂) (hb : b ≤ b') (hc : c ≤ c') :
    auxDef_7125 p₁ b c ≤ auxDef_7125 p₂ b' c' :=
  max_le_max hp (add_le_add hb hc)

theorem computable_lem_268 : Primrec fun x : ℕ × ℕ × ℕ => auxDef_7125 x.1 x.2.1 x.2.2 :=
  Primrec.nat_max.comp Primrec.fst
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))

theorem computable_lem_212 : Computable fun x : ℕ × ℕ × ℕ => auxDef_7125 x.1 x.2.1 x.2.2 :=
  computable_lem_268.to_comp

theorem computable_lem_157 :
    Primrec fun x : ℕ × ℕ × ℕ => auxDef_13160 x.1 x.2.1 x.2.2 :=
  Primrec.nat_max.comp Primrec.fst (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))

theorem computable_lem_720 :
    Computable fun x : ℕ × ℕ × ℕ => auxDef_13160 x.1 x.2.1 x.2.2 :=
  computable_lem_157.to_comp

theorem aux_lt_lem_1118 {g : ℕ} (hg : 0 < g) : g < g * auxDef_4242 g - 2 := by
  have h : 5 ≤ auxDef_4242 g := by
    unfold auxDef_4242
    omega
  have := Nat.mul_le_mul_left g h
  omega

theorem mvpoly_le_of_prime_lem (h_step_23599 : mvpolyPrimeDef_12) (hoff : primeCoeffAevalDef_3)
    (h_step_11414 : primeCoeffDef_7) {𝒞 : Cone} {c : ℕ} (hc : 𝒞.mvpolyPolyEvalDef_13 c) {p : ℕ}
    [Fact p.Prime] {k D : Type} [Field k] [Infinite k] [Finite D]
    {x : D → aux_sym_3628 p (𝒞.θ ⊕ 𝒞.η) k} (hx : ∀ j, 𝒞.aux_decl_954 (x j)) {g e b b' : ℕ} (hb : b ≤ b')
    (h_step_51285 : b = b' ∨ 0 < b ∨ g < e) (hp : b' + c < p) {P : 𝒞.Φ → AuxStruct4 k 𝒞.depth}
    (hP : 𝒞.WittPrimeCoeffStruct x g (p * e + b) P) :
    ∃ P' : 𝒞.Φ → AuxStruct4 k 𝒞.depth, 𝒞.WittPrimeCoeffStruct x g (p * e + b') P' ∧
      ∀ f, (P' f).totalDegree ≤ p * (e + 1) := by
  have hQ : ∃ Q : 𝒞.Φ → AuxStruct4 k 𝒞.depth, 𝒞.WittPrimeCoeffStruct x g (p * e + b') Q := by
    rcases h_step_51285 with rfl | h_step_51285
    · exact ⟨P, hP⟩
    have hw : ¬ p ∣ p * e + b ∨ p * g < p * e + b := by
      refine h_step_51285.imp (fun h0 hdvd => ?_) fun aux_sym_1561 => ?_
      · have := Nat.le_of_dvd h0 ((Nat.dvd_add_right (dvd_mul_right p e)).mp hdvd)
        omega
      · have := Nat.mul_lt_mul_of_pos_left aux_sym_1561 (Fact.out : p.Prime).pos
        omega
    have h := h_step_11414 𝒞 p k D x g (p * e + b) (b' - b) P (fun j => ?_) hP
    · rwa [add_assoc, Nat.add_sub_cancel' hb] at h
    · obtain ⟨f, hf⟩ := hP.exists_ne_zero j
      exact hoff 𝒞 p k (x j) g _ (P f) (hx j).1 (hP.homogeneous f) (hP.aux_sym_10940 f) hf hw
  obtain ⟨Q, hQ⟩ := hQ
  obtain ⟨P', hP', aux_sym_8921⟩ := h_step_23599 𝒞 c hc p k D x g _ Q hx hQ
  refine ⟨P', hP', fun f => (aux_sym_8921 f).trans ?_⟩
  rw [mul_add, mul_one]
  omega

theorem aux_lem_28762 (aux_sym_11019 : mvpolyIdealPrimeDef_8) (h_step_55061 : mvpolyPolyPrimeDef_9)
    (h_step_23599 : mvpolyPrimeDef_12) (hoff : primeCoeffAevalDef_3) (h_step_11414 : primeCoeffDef_7) :
    auxDef_6855 auxDef_7125 := by
  intro 𝒞 g e b b' p₁ c hg ⟨root, q, aux_sym_5102, hq, h_step_22709, hA⟩ hc hb h_step_51285 d p _ hp x hx
  obtain ⟨c₀, hc₀⟩ := aux_sym_11019 𝒞
  obtain ⟨hsep, h_step_41585⟩ := hA p ((le_max_left _ _).trans_lt hp)
  obtain ⟨P, hP⟩ := h_step_55061 𝒞 p _ root q g (p * e + b) c₀ aux_sym_5102 hq h_step_22709 hsep (fun ω hω => by
    obtain ⟨𝒮, 𝒜, hρ, hdim, hw⟩ := h_step_41585 ω hω
    rw [← hdim]
    exact hc₀ p _ _ 𝒮 𝒜 _ hρ (hdim ▸ hg) hw) _ x hx
  obtain ⟨P', h, aux_sym_8921⟩ := mvpoly_le_of_prime_lem h_step_23599 hoff h_step_11414 hc hx hb h_step_51285
    ((le_max_right _ _).trans_lt hp) hP
  exact ⟨P', fun f => ⟨h.homogeneous f, aux_sym_8921 f, h.aux_sym_10940 f⟩, h.exists_ne_zero,
    fun S _ _ y hy => ⟨h.cross S y hy, h.scale S y hy⟩⟩

theorem aux_lem_26830 (h : auxDef_6855 auxDef_7125) :
    auxDef_1227 auxDef_13160 :=
  fun 𝒞 g e b b' p₁ s hg hA hs =>
    h 𝒞 g e b b' p₁ (s * s) hg hA (aux_lem_10310 hs)

theorem aux_lem_16250 (h_step_23599 : mvpolyPrimeDef_12) (hoff : primeCoeffAevalDef_3)
    (h_step_11414 : primeCoeffDef_7) : auxDef_13266 auxDef_7125 := by
  intro 𝒞 g e b b' c p₁ hS hc hb h_step_51285 d p _ hp x hx
  obtain ⟨P, aux_sym_8921, aux_sym_8036, h_step_25479⟩ := hS d p ((le_max_left _ _).trans_lt hp) x hx
  obtain ⟨P', h, aux_sym_8921⟩ := mvpoly_le_of_prime_lem h_step_23599 hoff h_step_11414 hc hx hb h_step_51285
    ((le_max_right _ _).trans_lt hp) ⟨fun f => (aux_sym_8921 f).1, fun f => (aux_sym_8921 f).2.2, aux_sym_8036,
      fun S _ _ y hy => (h_step_25479 S y hy).1, fun S _ _ y hy => (h_step_25479 S y hy).2⟩
  exact ⟨P', fun f => ⟨h.homogeneous f, aux_sym_8921 f, h.aux_sym_10940 f⟩, h.exists_ne_zero,
    fun S _ _ y hy => ⟨h.cross S y hy, h.scale S y hy⟩⟩

end aux_sym_5167.aux_sym_6953.AuxNs3439
