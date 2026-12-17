import Proofs.NumberField.NumberFieldMvpolyMatrix120
import Proofs.NumberField.NumberFieldMvpolyMatrix121
import Proofs.Derivation.DerivationMvpolyPolyEq45

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2206.AuxNs6655
open MvPolynomial NumberField aux_sym_6671.AuxNs6498 aux_sym_1752
open Subring (inclusion)
open Ideal (span mem_span_singleton)
variable {D : AuxStruct54} {C : D.AuxNs171} {s : AuxNs38} {K : aux_sym_6424} {W : aux_sym_1752 D C s K} {l N p M : ℕ} {H : aux_sym_7836.AuxNs4060 s.N l} {v : aux_sym_360 p} {y : aux_sym_3583 D.n ℝ}
  {R R' Q Q' B : Type} [CommRing R] [CommRing R'] [CommRing Q] [CommRing Q'] [CommRing B] {δ : W.AuxStruct249 v M R} {δ' : W.AuxStruct249 v M R'}
  {δ₁ : W.AuxStruct249 v M Q} {η : R →+* Q} {η' : R' →+* Q} {S S' : Subring W.F} {i i' : Fin (C.r 3)} {j j' : Fin W.n}

abbrev aux_sym_9773 (δ₁ : W.AuxStruct249 v M Q) (δ' : W.AuxStruct249 v M R') (η' : R' →+* Q) : Prop :=
  W.S δ'.j ≤ δ₁.S ∧ ∀ (a : W.S δ'.j) (b : δ₁.S), a.1 = b.1 → η' (δ'.φ a) = δ₁.lam b
theorem aux_sym_9054 (c : aux_sym_9773 δ₁ δ' η') {x} (t : δ₁.aux_sym_6738 x y) : W.aux_sym_3628 y ((aux_sym_5049 v (x.comp η')).comp δ'.φ) := fun a =>
  (congrArg (aux_sym_5049 v x) (c.2 a ⟨a, c.1 a.2⟩ rfl)).symm ▸ t ⟨a, c.1 a.2⟩
variable (A : W.AuxNs5052 H N)
def aux_sym_1305 (j : Fin W.n) (l : Fin (C.r 3)) : W.S j := ⟨_, A.aux_mem_lem_1739 l⟩
def aux_sym_5270 (j : Fin W.n) : 𝓞 K →+* W.S j := W.κ.codRestrict _ A.aux_mem_lem_64
theorem aux_decl_182 : aux_sym_1305 A j (W.i j) = 1 := Subtype.ext (div_self (A.aux_sym_1398 j))
include A
theorem aux_sym_4369 (aux_sym_3403 : matrixRingHomDef_5) (δ : W.AuxStruct249 v M R) : δ.φ.Etale := ((aux_sym_3403 _ _ _ (A.aux_sym_4369 δ.j).1).2.2.2.1 R δ.φ).1.1 δ.aux_sym_8744.1
theorem of_ring_hom_complex_lem_60 (l : W.S j ≤ S) (e : S' = S ⊔ W.S j') {ε : S' →+* ℂ} (t : ∀ a : S', a.1 ∈ S → W.aux_sym_9184 y a (ε a)) : W.aux_sym_3628 y ε := fun a => by
  have m := l (A.aux_mem_lem_1720 j')
  have n := A.aux_ne_zero_lem_551 (j' := j') aux_lem_5485 (A.aux_sym_1398 j)
  obtain rfl := e.trans (A.aux_eq_lem_14319 l j')
  obtain ⟨k, u⟩ := a.2
  let h : aux_sym_7481 S _ m := ⟨_, aux_le_lem_1737 m m⟩
  have z := pow_ne_zero k ((IsUnit.of_mul_eq_one (a := h) ⟨_, aux_mem_lem_368 m⟩ (Subtype.ext (mul_inv_cancel₀ n))).map ε).ne_zero
  have := A.aux_decl_448 (t (h ^ k * a) u) ((t h m).pow k) z
  rwa [map_mul, map_pow, mul_div_cancel_left₀ _ z, show (h ^ k * a).1 / h.1 ^ k = a from mul_div_cancel_left₀ _ (pow_ne_zero k n)] at this
theorem aux_sym_5619 [IsLocalRing B] (χ : S →+* B) (h : ∀ a : S, IsUnit (χ a) → a.1⁻¹ ∈ S) (k : ∀ a, W.κ a ∈ S) (w : ∀ l, W.f i l ∈ S)
    (n : W.ζ 1 i ≠ 0) (u : IsUnit (N : B)) {T} (m : T ∈ C.𝒯 3) (t : ∀ l ∈ T, IsUnit (χ ⟨_, w l⟩)) : ∃ j, W.S j ≤ S := by
  obtain ⟨a, b, c, e⟩ := A.aux_sym_5928 T m i n
  have := congrArg χ (Subtype.ext (by simpa [eval₂_mul] using e) : (N : S) ^ a * (∏ l ∈ T, ⟨_, w l⟩) ^ b =
    ∑ j, ⟨_, aux_lem_80 k w (c j)⟩ * ⟨_, aux_lem_80 k w (W.U j)⟩)
  simp only [map_mul, map_pow, map_prod, map_sum, map_natCast] at this
  obtain ⟨j, -, q⟩ := IsLocalRing.exists_of_isUnit_sum (this ▸ (u.pow a).mul ((IsUnit.prod_iff.2 t).pow b))
  exact ⟨j, A.aux_eq_lem_11434.ge.trans (A.aux_le_lem_2897 aux_lem_5485 n k (h N ((map_natCast χ N).symm ▸ u)) w (h _ (isUnit_of_mul_isUnit_right q)))⟩
theorem aux_sym_9261 (hp : p.Prime) (δ : W.AuxStruct249 v M R) {a : 𝓞 K} (h : v.V.valuation (a : K) < 1) : (p : R) ∣ δ.φ (aux_sym_5270 A _ a) := by
  have := A.fin.1
  have : NumberField K := ⟨⟩
  obtain ⟨x, y, t⟩ := δ.pt
  have := (Ideal.Quotient.isDomain_iff_prime _).1 δ.aux_sym_8744.2.2
  refine mem_span_singleton.1 (((Ring.DimensionLEOne.maximalOfPrime (fun z => Nat.cast_ne_zero.2 hp.ne_zero (z.le (x := (p : 𝓞 K)) (by simp)))
    (Ideal.comap_isPrime (δ.φ.comp (aux_sym_5270 A _)) (span {(p : R)}))).eq_of_le (Ideal.comap_ne_top _ (Ideal.comap_ne_top x
      (IsLocalRing.maximalIdeal.isMaximal _).ne_top)) (Ideal.comap_mono ((Ideal.span_singleton_le_iff_mem _).2 ?_))).ge (x := a) ?_)
  · exact (v.V.valuation_lt_one_iff _).2 (by simpa using v.lt)
  · exact (v.V.valuation_lt_one_iff _).2 ((congrArg _ ((t _).aux_lem_361 (A.aux_lem_10138 t.aux_sym_208 a))).trans_lt h)
variable [Fact p.Prime] {a b : AuxStruct121 v C s M} {ι : R →+* a.R} {ι' : R' →+* b.R}
omit A in
theorem up (aux_sym_7045 : auxDef_13510) (h : AuxNs346 a δ ι) (f : R →+* B) (c : aux_sym_1951 p B) : ∃! f' : a.R →+* B, f'.comp ι = f :=
  ((aux_sym_7045 p _ R _ Fact.out δ.aux_sym_8744).2 a.R ι h.cp).2.2.2.2.1 B f c
omit A in
theorem aux_decl_359 (h : AuxNs346 a δ ι) : aux_sym_574 a.d (ι ∘ δ.φ ∘ (W.P δ.j).t) := fun i j => (congrArg _ (h.t j).1.symm).trans (a.dt i j)
variable (P : W.AuxNs635 N v)
include P
theorem co (sat : auxDef_6004) (h : AuxNs346 a δ ι) {f} (c : AuxStruct9 a i f) (l) : ι (δ.φ (aux_sym_1305 A _ l)) = ι (δ.φ (aux_sym_1305 A _ i)) * f l :=
  ((((sat _ _ _ _ W _ H N A p v P M R δ a ι h).2.2.1 _ fun _ => rfl).2 i f c l).symm.trans (mul_comm _ _))
theorem aux_sym_216 (aux_sym_7045 : auxDef_13510) (aux_sym_5923 : auxDef_9754) (fb : auxDef_11671) (mk : ringHomDef_87) (aux_sym_7136 : ringHomDef_51) (h : AuxNs346 a δ ι) (h' : AuxNs346 b δ' ι') (m : δ₁.aux_sym_328 δ 1 η) (c : aux_sym_9773 δ₁ δ' η')
    {γ} (g : γ ∈ D.aux_sym_5807 3) {x} (t : δ₁.aux_sym_6738 x y) (t' : δ'.aux_sym_6738 (x.comp η') (aux_sym_47 γ y)) {ι₁ : Q →+* Q'} (cp : aux_sym_7783 p ι₁) (aux_sym_3044 : aux_sym_1951 p B)
    {ζ : Q' →+* B} {ξ aux_sym_444} (z : (ζ.comp ι₁).comp η = RingHom.comp ξ ι) (z' : (ζ.comp ι₁).comp η' = RingHom.comp aux_sym_444 ι') :
    ∃ (c : AuxStruct121 v C s M) (e : Q' ≃+* c.R) (δ₂ : W.AuxStruct249 v M Q), AuxNs346 c δ₂ (e.toRingHom.comp ι₁) ∧ δ₂.aux_sym_6738 x y ∧ ∃ θ θ' k k', Over c a θ k 1 ∧
      Over c b θ' k' (aux_sym_3395 γ.1) ∧ (ζ.comp e.symm.toRingHom).comp θ = ξ ∧ (ζ.comp e.symm.toRingHom).comp θ' = aux_sym_444 := by
  have le := sup_le δ₁.aux_sym_8942.le c.1
  obtain ⟨δ₂, m', t₂, k⟩ := (fb _ _ _ _ W _ H N A p v P M Q δ₁ M R' δ').2 1 _ η' x y (aux_lem_11085 g) (by simp)
    ⟨fun _ ⟨u, q, e⟩ => c.1 ((A.aux_eq_lem_9244 g q).symm.trans e ▸ q), fun a b => ((aux_sym_5923 _ _ _ _ W _ H N A _ _).2.1 γ g a b).imp (@le _) (@le _)⟩
    (fun a b e => c.2 a b ((A.aux_eq_lem_9244 g a.2).symm.trans e)) t ((aux_eq_lem_2869 γ y).symm ▸ t')
  obtain ⟨d, e, h₂⟩ := mk _ _ _ _ W _ H N A p v P M Q δ₂ Q' ι₁ cp
  obtain ⟨⟨θ, q, -⟩, o⟩ := aux_sym_7136 _ _ _ _ W _ H N A p v P M Q δ₂ d _ h₂ M R δ a ι η h
  obtain ⟨⟨θ', q', -⟩, o'⟩ := aux_sym_7136 _ _ _ _ W _ H N A p v P M Q δ₂ d _ h₂ M R' δ' b ι' η' h'
  obtain ⟨u, o⟩ := (o θ q).1 _ (k _ _ _ _ _ m)
  obtain ⟨u', o'⟩ := (o' θ' q').1 _ m'
  exact ⟨d, e, δ₂, h₂, t₂, θ, θ', u, u', o, o', (up aux_sym_7045 h _ aux_sym_3044).unique (by rw [RingHom.comp_assoc, q, ← RingHom.comp_assoc, aux_sym_2758, z]) rfl,
    (up aux_sym_7045 h' _ aux_sym_3044).unique (by rw [RingHom.comp_assoc, q', ← RingHom.comp_assoc, aux_sym_2758, z']) rfl⟩
theorem aux_lem_22678 (aux_sym_7045 : auxDef_13510) (aux_sym_5923 : auxDef_9754) (fb : auxDef_11671) (mk : ringHomDef_87) (aux_sym_7136 : ringHomDef_51) (h : AuxNs346 a δ ι) (h' : AuxNs346 b δ' ι') (m : δ₁.aux_sym_328 δ 1 η) (c : aux_sym_9773 δ₁ δ' η')
    {x} (t : δ₁.aux_sym_6738 x y) (t' : δ'.aux_sym_6738 (x.comp η') y) (aux_sym_3044 : aux_sym_1951 p B) {ζ : Q →+* B} {ξ aux_sym_444} (z : ζ.comp η = RingHom.comp ξ ι)
    (z' : ζ.comp η' = RingHom.comp aux_sym_444 ι') : ∃ c ∈ W.auxDef_38 v M, ∃ θ θ' k k' ζ', Over c a θ k 1 ∧ Over c b θ' k' 1 ∧
      RingHom.comp ζ' θ = ξ ∧ RingHom.comp ζ' θ' = aux_sym_444 := by
  obtain ⟨⟨Q', _, ι₁, cp⟩, k⟩ := aux_sym_7045 p _ Q _ Fact.out δ₁.aux_sym_8744
  obtain ⟨ζ, rfl, -⟩ := (k Q' ι₁ cp).2.2.2.2.1 B ζ aux_sym_3044
  obtain ⟨c, e, δ₂, h₂, -, θ, θ', k, k', o, o', q⟩ := aux_sym_216 A P aux_sym_7045 aux_sym_5923 fb mk aux_sym_7136 h h' m c (one_mem _) t ((aux_sym_324 y).symm ▸ t') cp aux_sym_3044 z z'
  exact ⟨c, ⟨Q, _, δ₂, _, h₂⟩, θ, θ', k, k', _, o, aux_sym_1308 ▸ o', q⟩
theorem ring_hom_eq_lem_94 (fb : auxDef_11671) (sat : auxDef_6004) (h : AuxNs346 a δ ι) (h' : AuxNs346 b δ' ι') {f f'} (c : AuxStruct9 a i f) (c' : AuxStruct9 b i' f') (aux_sym_3044 : aux_sym_1951 p B)
    (aux_sym_3338 : IsDomain (B ⧸ span {(p : B)})) {ξ : a.R →+* B} {aux_sym_444 : b.R →+* B} (e : ∀ l l', ξ (f l) * aux_sym_444 (f' l') = ξ (f l') * aux_sym_444 (f' l)) :
    ∃ (Q : Type) (_ : CommRing Q) (δ₁ : W.AuxStruct249 v M Q) (η : R →+* Q) (η' : R' →+* Q) (ζ : Q →+* B), δ₁.aux_sym_328 δ 1 η ∧ δ₁.j = δ.j ∧
      δ₁.S = δ.S ⊔ W.S δ'.j ∧ (∀ (a : W.S δ'.j) (b : δ₁.S), a.1 = b.1 → η' (δ'.φ a) = δ₁.lam b) ∧ ζ.comp η = ξ.comp ι ∧
        ζ.comp η' = aux_sym_444.comp ι' :=
  (fb _ _ _ _ W _ H N A p v P M R δ M R' δ').1 B _ _ _ ((Ideal.Quotient.isDomain_iff_prime _).1 aux_sym_3338) (Ideal.mem_span_singleton_self _)
    (fun a u => by simpa [add_comm] using Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot _ u) 1) aux_sym_3044.toIsHausdorff
    fun l l' u w u' w' e1 e2 aux_sym_7858 aux_sym_755 => by
      rw [(Subtype.ext e1 : u = aux_sym_1305 A _ l), (Subtype.ext e2 : w = aux_sym_1305 A _ l'), (Subtype.ext aux_sym_7858 : u' = aux_sym_1305 A _ l), (Subtype.ext aux_sym_755 : w' = aux_sym_1305 A _ l'),
        ξ.comp_apply, ξ.comp_apply, aux_sym_444.comp_apply, aux_sym_444.comp_apply, co A P sat h c l, co A P sat h c l', co A P sat h' c' l,
        co A P sat h' c' l', map_mul, map_mul, map_mul, map_mul, mul_mul_mul_comm, e, mul_mul_mul_comm]
theorem aux_sym_3869 (aux_sym_1508 : auxDef_13631) (aux_sym_7045 : auxDef_13510) (aux_sym_2215 : idealRingHomSubringDef) (pt : AuxNs189) (aux_sym_5923 : auxDef_9754) (aux_sym_8248 : complexDef_643) (fb : auxDef_11671) (mk : ringHomDef_87) (aux_sym_7136 : ringHomDef_51) (sat : auxDef_6004) :
    idealRingHomSubringDef_3 (W.auxDef_38 v) := by
  rintro M - a ⟨R, _, δ, ι, h⟩ b ⟨R', _, δ', ι', h'⟩ i f i' f' cf cf' B _ W₀ j ξ aux_sym_444 aux_sym_3044 aux_sym_3338 hW pr aux_sym_7211 cr
  have hp : p.Prime := Fact.out
  obtain ⟨Q, _, δ₁, η, η', ζ, m, -, aux_sym_5370, c, z, z'⟩ := ring_hom_eq_lem_94 A P fb sat h h' cf cf' aux_sym_3044 aux_sym_3338 cr
  obtain ⟨Q', _, ι₀, cp⟩ := (aux_sym_7045 p _ Q _ hp δ₁.aux_sym_8744).1
  obtain ⟨c₁, e₁, h₁⟩ := mk _ _ _ _ W _ H N A p v P _ Q δ₁ Q' ι₀ cp
  generalize e₁.toRingHom.comp ι₀ = ι₁ at h₁
  have op := fun (R : Type) [CommRing R] (δ : W.AuxStruct249 v (3 * M) R) (a : AuxStruct121 v C s (3 * M)) ι (h : AuxNs346 a δ ι) =>
    aux_sym_2215 p v.V _ R _ hp v.lt P.pr.2.2.1 δ.aux_sym_8744 a.R B ι a.d W₀ j h.cp (aux_decl_359 h) aux_sym_3044 aux_sym_3338 fun x r c0 => by
      obtain ⟨⟨δ₃, -, -, k⟩, k', -⟩ := aux_sym_8248 _ _ _ _ W _ H N A p v P _ R δ
      obtain ⟨y, t⟩ := ((aux_sym_8248 _ _ _ _ W _ H N A p v P _ R δ₃).2.1 (x.comp ι)).1 rfl
      obtain ⟨-, δ', -, t'⟩ := (k' (x.comp ι)).2 y ((k _ _).1 t)
      obtain ⟨a', e, h'⟩ := mk _ _ _ _ W _ H N A p v P _ R δ' a.R ι h.cp
      exact e.symm_apply_apply r ▸ hW a' ⟨R, _, δ', _, h'⟩ (x.comp e.symm.toRingHom) y _ (e r) ((h'.on _ _ _).2 ⟨by rwa [aux_sym_2758], rfl⟩)
        fun i => aux_lem_24467 aux_sym_1508 aux_sym_7045 hp δ.aux_sym_8744 h.cp (aux_decl_359 h) e.toRingHom a'.aux_sym_7045 c0 _
  obtain ⟨ζ, rfl, -⟩ := up aux_sym_7045 h₁ ζ aux_sym_3044
  obtain ⟨x, hx⟩ := (op Q δ₁ c₁ ι₁ h₁).1 ζ
  have key : ∀ (R : Type) [CommRing R] (δ : W.AuxStruct249 v (3 * M) R) (a : AuxStruct121 v C s (3 * M)) ι, AuxNs346 a δ ι → ∀ (η : R →+* Q) ξ,
      (ζ.comp ι₁).comp η = RingHom.comp ξ ι → ringHomSubringDef_7 a j ξ → ∃ y, δ.aux_sym_6738 ((x.comp ι₁).comp η) y := fun R _ δ a ι h η ξ z ⟨x₀, y₀, _, o, q⟩ => by
    obtain ⟨θ, t, -⟩ := up aux_sym_7045 h (ι₁.comp η) c₁.aux_sym_7045
    obtain rfl : ζ.comp θ = ξ := (up aux_sym_7045 h _ aux_sym_3044).unique ((congrArg ζ.comp t).trans z) rfl
    have := ((aux_sym_7045 p _ R _ hp δ.aux_sym_8744).2 a.R ι h.cp).2.1
    have := x₀.charZero
    have E := (op R δ a ι h).2 x₀ (x.comp θ) fun r al w w' e e' => by
      obtain ⟨u, u1, aux_sym_8753⟩ := q r fun i => eq_zero_of_derivation_lem_2 _ al
      obtain ⟨u', v1, v2⟩ := hx (θ r) fun i => aux_lem_24467 aux_sym_1508 aux_sym_7045 hp δ.aux_sym_8744 h.cp (aux_decl_359 h) θ c₁.aux_sym_7045 (fun i => eq_zero_of_derivation_lem_2 _ al) _
      rw [Subtype.ext (e.trans u1.symm), Subtype.ext (e'.trans v1.symm)]
      exact aux_sym_8753.symm.trans v2
    have o := ((h.on _ _ _).1 o).1
    exact ((pt _ _ _ _ W _ H N A δ.j).2.2 v.V _ δ.S _ δ.aux_sym_8942).1 fun b c e => (congrArg Subtype.val ((E _ ((aux_sym_3904 e).algHom
      (ι.comp δ.lam).toIntAlgHom)).trans (congrArg x (DFunLike.congr_fun t _)))).symm.trans ((o b).aux_lem_361 (e ▸ A.aux_lem_23390 o.aux_sym_208 c))
  obtain ⟨y, t⟩ := key R δ a ι h η ξ z pr
  obtain ⟨y', t'⟩ := key R' δ' b ι' h' η' aux_sym_444 z' aux_sym_7211
  replace t : δ₁.aux_sym_6738 (x.comp ι₁) y := of_ring_hom_complex_lem_60 A δ.aux_sym_8942.le aux_sym_5370 fun u k => (m.2.1 ⟨u, k⟩).elim fun _ e =>
    (congrArg (aux_sym_5049 v (x.comp ι₁)) (e.trans (congrArg δ₁.lam (Subtype.ext (A.aux_eq_lem_9181 u.1) : _ = u)))) ▸ t ⟨u, k⟩
  have c : aux_sym_9773 δ₁ δ' η' := ⟨le_sup_right.trans aux_sym_5370.ge, c⟩
  obtain ⟨γ, g, rfl⟩ := (((pt _ _ _ _ W _ H N A δ'.j).2.1 _).2 y y' (aux_sym_9054 c t)).1 (t'.aux_sym_81 δ'.aux_sym_8942.le)
  obtain ⟨d, e, δ₂, h₂, t₂, θ, θ', k, k', o, o', q, q'⟩ := aux_sym_216 A P aux_sym_7045 aux_sym_5923 fb mk aux_sym_7136 h h' m c g t t' h₁.cp aux_sym_3044 z z'
  exact ⟨γ, g, d, ⟨Q, _, δ₂, _, h₂⟩, θ, θ', k, k', _, o, o', q, q', x.comp e.symm.toRingHom, y, _, (h₂.on _ _ _).2 ⟨by rwa [aux_sym_2758], rfl⟩,
    fun r c0 => hx _ fun i => aux_lem_24467 aux_sym_1508 aux_sym_7045 hp δ₂.aux_sym_8744 h₂.cp (aux_decl_359 h₂) e.symm.toRingHom c₁.aux_sym_7045 c0 _⟩
omit A P

theorem aux_sym_10046 (aux_sym_1508 : auxDef_13631) (aux_sym_3403 : matrixRingHomDef_5) (aux_sym_7045 : auxDef_13510) (aux_sym_9403 : powerSeriesRingHomComplexDef) (aux_sym_2215 : idealRingHomSubringDef) (pt : AuxNs189) (aux_sym_5923 : auxDef_9754) (aux_sym_8248 : complexDef_643) (fb : auxDef_11671) (aux_sym_9502 : ringHomDef_24) (mk : ringHomDef_87)
    (aux_sym_7136 : ringHomDef_51) (sat : auxDef_6004) : aux_sym_8862 := fun D C s K W _ H N A p _ v P 𝒢 ok => ⟨by
  rintro a ⟨R, _, δ, ι, h⟩ b ⟨R', _, δ', ι', h'⟩ i f f' cf cf' B _ ξ aux_sym_444 aux_sym_3044 aux_sym_3338 e
  obtain ⟨Q, _, δ₁, η, η', ζ, m, -, aux_sym_5370, c, z, z'⟩ := ring_hom_eq_lem_94 A P fb sat h h' cf cf' aux_sym_3044 aux_sym_3338 (ξ := ξ) (aux_sym_444 := aux_sym_444) fun l l' => by rw [e, e, mul_comm]
  have c : aux_sym_9773 δ₁ δ' η' := ⟨le_sup_right.trans aux_sym_5370.ge, c⟩
  obtain ⟨x, y, t⟩ := δ₁.pt
  obtain ⟨y', t'⟩ := ((aux_sym_8248 _ _ _ _ W _ H N A p v P _ R' δ').2.1 (x.comp η')).1 rfl
  obtain ⟨-, p2, aux_sym_838⟩ := pt _ _ _ _ W _ H N A δ'.j
  exact aux_lem_22678 A P aux_sym_7045 aux_sym_5923 fb mk aux_sym_7136 h h' m c t (((aux_sym_838 _ _ _ _ δ'.aux_sym_8942).2 y' y t').2 (((p2 _).2 y' y (t'.aux_sym_81 δ'.aux_sym_8942.le)).1 (aux_sym_9054 c t))) aux_sym_3044 z z',
  aux_sym_3869 A P aux_sym_1508 aux_sym_7045 aux_sym_2215 pt aux_sym_5923 aux_sym_8248 fb mk aux_sym_7136 sat, by
  rintro M a ⟨R, _, δ, ι, h⟩ i f cf k _ _ _ ξ ⟨T, hT, ho⟩
  let β := algebraMap (PowerSeries k) (LaurentSeries k)
  let χ := (ξ.comp ι).comp δ.φ
  have p0 : (p : PowerSeries k) = 0 := by rw [← map_natCast PowerSeries.C, CharP.cast_eq_zero, map_zero]
  have p1 : (p : LaurentSeries k) = 0 := by rw [← map_natCast β, p0, map_zero]
  have q : ∀ l, χ (aux_sym_1305 A _ l) = χ (aux_sym_1305 A _ i) * ξ (f l) := fun l => (congrArg ξ (co A P sat h cf l)).trans (map_mul _ _ _)
  have o := mul_ne_zero_iff.1 (((q _).symm.trans ((congrArg χ (aux_decl_182 A)).trans (map_one χ))).trans_ne one_ne_zero)
  obtain ⟨l₀, n₀, m₀⟩ := Set.exists_min_image {l | ξ (f l) ≠ 0} (fun l => (ξ (f l)).order) (Set.toFinite _) ⟨_, o.2⟩
  have h_step_11483 : Function.Injective β := IsFractionRing.injective _ _
  obtain ⟨Y, χ', aux_sym_2778, y2, h_step_28263⟩ := aux_sym_734 χ β h_step_11483
  have aux_sym_3308 : ∀ l' l, ξ (f l') ≠ 0 → (ξ (f l) ≠ 0 → (ξ (f l')).order ≤ (ξ (f l)).order) → W.f l' l ∈ Y := fun l' l n u =>
    Set.mem_of_eq_of_mem (div_div_div_cancel_right₀ (A.aux_sym_1398 _) _ _).symm (y2 (aux_sym_1305 A _ l) (aux_sym_1305 A _ l') ((q l').trans_ne (mul_ne_zero o.1 n)) (by
      rw [q l, q l', mul_div_mul_left _ _ o.1]; exact aux_sym_7164 n u))
  have aux_sym_5690 : ∀ l, ξ (f l) ≠ 0 → W.ζ 1 l ≠ 0 := fun l n z => mul_ne_zero o.1 n (by
    rw [← q, show aux_sym_1305 A _ l = 0 from Subtype.ext (div_eq_zero_iff.2 (.inl z)), map_zero])
  obtain ⟨j', le⟩ := aux_sym_5619 A χ' aux_sym_2778 (fun c => div_one (W.κ c) ▸ y2 (aux_sym_5270 A _ c) 1 (by simp) (by
      rw [map_one, div_one]
      exact (IsIntegrallyClosed.isIntegral_iff (R := PowerSeries k)).1 (of_ring_hom_lem_144 (χ.comp (aux_sym_5270 A _)) (RingOfIntegers.isIntegral c))))
    (fun l => aux_sym_3308 l₀ l n₀ (m₀ l)) (aux_sym_5690 _ n₀) (map_natCast (PowerSeries.C (R := k)) N ▸ (Ne.isUnit fun z =>
      P.pr.2.1 (((CharP.cast_eq_zero_iff k p N).1 z).mul_left 3)).map _) hT fun l m => (IsUnit.of_mul_eq_one
        ⟨_, aux_sym_3308 l l₀ (ho l m).1 ((ho l m).2 l₀)⟩ (Subtype.ext ((aux_sym_2407 (aux_sym_5690 _ (ho l m).1) _).trans (div_self (aux_sym_5690 _ n₀))))).map χ'
  obtain ⟨_, aux_sym_5292, _, δs, -, hδ⟩ := (aux_sym_9502 _ _ _ _ W _ H N A p v P).2.2 𝒢 ok M δ.aux_sym_8942.aux_sym_10587.1 δ.aux_sym_1175
  obtain ⟨a', rfl, x, hx⟩ := hδ j' k (PowerSeries.constantCoeff.comp (χ'.comp (inclusion le))) fun b c e u => by
    obtain ⟨w, hw⟩ := aux_sym_9261 A Fact.out δ u
    have := h_step_28263 (inclusion le b) 1 1 (aux_sym_5270 A _ c) ((one_mul _).trans (e.trans (mul_one _).symm))
    rw [map_one, one_mul, show χ (aux_sym_5270 A _ c) = _ from congrArg (ξ.comp ι) hw, map_mul, map_natCast, p1, zero_mul, zero_mul] at this
    exact (congrArg PowerSeries.constantCoeff ((map_eq_zero_iff β h_step_11483).1 this)).trans (map_zero _)
  obtain ⟨x', e⟩ := (aux_sym_9403 _ _ _ (aux_sym_4369 A aux_sym_3403 (δs a'))).2 k _ x (RingHom.ext fun b => (hx b).symm)
  replace e : ∀ b, x' ((δs a').φ b) = χ' (inclusion le b) := DFunLike.congr_fun e
  obtain ⟨Q, _, δ₁, η, η', ζ, m, -, aux_sym_5370, c, z, z'⟩ := (fb _ _ _ _ W _ H N A p v P M R δ M _ (δs a')).1 _ ⊥ (ξ.comp ι) (β.comp x') Ideal.isPrime_bot p1
    (fun a u => by simp [Ideal.mem_bot.1 u]) (aux_lem_13713 p1).toIsHausdorff fun l l' u w u' w' e1 e2 aux_sym_7858 aux_sym_755 => by
      rw [β.comp_apply, β.comp_apply, e, e]
      exact h_step_28263 _ _ u w (show u.1 * w'.1 = w.1 * u'.1 by rw [e1, e2, aux_sym_7858, aux_sym_755]; unfold aux_sym_1752.f; ring)
  obtain ⟨x₁, y, t⟩ := δ₁.pt
  obtain ⟨-, δ', ⟨aux_sym_7117, -, aux_sym_10448⟩, t'⟩ := ((aux_sym_8248 _ _ _ _ W _ H N A p v P _ _ (δs a')).2.1 (x₁.comp η')).2 y (aux_sym_9054 ⟨le_sup_right.trans aux_sym_5370.ge, c⟩ t)
  obtain ⟨R', _, ι', cp⟩ := (aux_sym_7045 p _ _ _ Fact.out δ'.aux_sym_8744).1
  obtain ⟨b, e', h'⟩ := mk _ _ _ _ W _ H N A p v P _ _ δ' R' ι' cp
  obtain ⟨ω, rfl, -⟩ := up aux_sym_7045 h' x' (aux_lem_13713 p0)
  obtain ⟨d, hd, θ, θ', g, g', ζ', u⟩ := aux_lem_22678 A P aux_sym_7045 aux_sym_5923 fb mk aux_sym_7136 h h' m ⟨by rw [aux_sym_7117, aux_sym_5370]; exact le_sup_right,
    fun a b n => (congrArg η' (aux_sym_10448 a)).trans (c _ b n)⟩ t t' (aux_lem_13713 p1) z (aux_sym_444 := β.comp ω) z'
  exact ⟨b, ⟨_, _, δ', _, h'⟩, d, hd, θ, θ', g, g', ζ', ω, u⟩⟩

end aux_sym_6671.aux_sym_2206.AuxNs6655
