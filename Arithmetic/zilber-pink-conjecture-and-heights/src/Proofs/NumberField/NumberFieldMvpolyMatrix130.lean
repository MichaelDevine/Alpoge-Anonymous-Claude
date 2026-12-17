import Proofs.NumberField.NumberFieldMvpolyMatrixExists4

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2206.aux_sym_9640
open Matrix MvPolynomial NumberField aux_sym_6671.AuxNs6498 aux_sym_1752
open Subring (inclusion closure)
variable {D : AuxStruct54} {C : D.AuxNs171} {s : AuxNs38} {K : aux_sym_6424} {W : aux_sym_1752 D C s K} {y y' : aux_sym_3583 D.n ℝ} {a b : W.F} {S S' T : Subring W.F}
  {O : Subring ℂ} {M M' d p l N : ℕ} {α : aux_sym_5046 D.n ℚ} {i : Fin (C.r 3)} {j j' : Fin W.n} {σ : ℂ ≃+* ℂ} {u : ℕ → aux_sym_5046 D.n ℤ}
  {Ψ : W.F ≃+* W.F} {V : ValuationSubring ℂ} {v : aux_sym_360 p} {H : aux_sym_7836.AuxNs4060 s.N l}
variable {R R' Q : Type} [CommRing R] [CommRing R'] [CommRing Q]
theorem den {k : Type} [Field k] [NumberField k] (f : k →+* ℂ) (g : 𝓞 k →+* V) (e : ∀ a, (g a).1 = f a) (hp : p ≠ 0)
    (lt : V.valuation p < 1) (w : k) (m : f w ∈ V) : ∃ s b : 𝓞 k, IsUnit (g s) ∧ (s : k) * w = b := by
  let 𝔭 := (IsLocalRing.maximalIdeal V).comap g
  have n : 𝔭 ≠ ⊥ := fun z => Nat.cast_ne_zero.2 hp (z.le (show (p : 𝓞 k) ∈ 𝔭 from by
    rw [Ideal.mem_comap, map_natCast]; exact (V.valuation_lt_one_iff p).2 lt))
  have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 k) n (Localization.AtPrime 𝔭)
  obtain ⟨a, c, hc, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 k) w
  have c0 : algebraMap _ k c ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hc
  obtain ⟨r, h⟩ := ValuationRing.cond (algebraMap _ (Localization.AtPrime 𝔭) a) (algebraMap _ _ c)
  obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔭.primeCompl r
  have u : IsUnit (g s) := IsLocalRing.notMem_maximalIdeal.1 s.2
  simp only [IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_eq_iff_eq_mul, ← map_mul,
    (IsLocalization.injective _ 𝔭.primeCompl_le_nonZeroDivisors).eq_iff] at h
  rcases h with h | h <;> have h := congrArg (algebraMap _ k) h <;> rw [map_mul, map_mul] at h
  · have q : algebraMap _ k b * (algebraMap _ k a / algebraMap _ k c) = algebraMap _ k s.1 := by field_simp; linear_combination h
    exact ⟨b, s, isUnit_of_mul_isUnit_left (y := ⟨_, m⟩) (by
      rwa [show g b * ⟨_, m⟩ = g s from Subtype.ext ((congrArg (· * _) (e b)).trans
        ((f.map_mul _ _).symm.trans ((congrArg f q).trans (e s).symm)))]), q⟩
  · exact ⟨s, b, u, show algebraMap _ k s.1 * _ = algebraMap _ k b by field_simp; linear_combination -h⟩
theorem aux_lem_8145 [IsDomain R] : IsDomain (R ⧸ Ideal.span {((0 : ℕ) : R)}) :=
  (Ideal.Quotient.isDomain_iff_prime _).2 (by rw [Nat.cast_zero, Ideal.span_singleton_zero]; exact Ideal.isPrime_bot)
variable (A : W.AuxNs5052 H N)
def aux_sym_9174 (j) : 𝓞 K →+* W.S j := W.κ.codRestrict _ A.aux_mem_lem_64
def aux_sym_5059 (j : Fin W.n) (l : Fin (C.r 3)) : W.S j := ⟨W.f (W.i j) l, A.aux_mem_lem_1739 l⟩
def aux_decl_254 (j j' : Fin W.n) : W.S j := ⟨_, A.aux_mem_lem_1720 j'⟩
def aux_sym_9048 (V : ValuationSubring ℂ) : 𝓞 K →+* V := ((algebraMap K ℂ).comp (algebraMap _ K)).codRestrict V fun a => by
  obtain ⟨c, x, -, z⟩ := A.aux_sym_10288 a
  obtain ⟨c', m, e⟩ := alg_hom_iff_lem_22.1 (A.mem_of_complex_lem_155 V a)
  rw [(algebraMap aux_sym_4014 W.F).injective (e.trans z), x] at m
  exact m
theorem eval_eq_of_ring_hom_lem_7 (μ : W.S j →+* R) : μ (aux_decl_254 A j j') = eval₂ (μ.comp (aux_sym_9174 A j)) (μ ∘ aux_sym_5059 A j) (W.U j') := by
  rw [← eval₂_comp_left]
  exact congrArg μ (Subtype.ext (eval₂_comp_left (W.S j).subtype (aux_sym_9174 A j) (aux_sym_5059 A j) (W.U j')).symm)
theorem aux_eq_lem_4542 : aux_decl_254 A j j * ⟨_, (A.aux_sym_9409.1 le_rfl).2.2⟩ = 1 := Subtype.ext (mul_inv_cancel₀ (A.gen j).2.1)
theorem eq_of_ring_hom_lem_439 {μ ν : W.S j →+* R} (k : μ.comp (aux_sym_9174 A j) = ν.comp (aux_sym_9174 A j)) (f : μ ∘ aux_sym_5059 A j = ν ∘ aux_sym_5059 A j) : μ = ν := by
  have i : ∀ a b, b * a = 1 → μ b = ν b → μ a = ν a := fun a b e h => left_inv_eq_right_inv (a := μ b)
    (by rw [← map_mul, mul_comm, e, map_one]) (by rw [h, ← map_mul, e, map_one])
  refine eq_of_ring_hom_lem_267 (A.gen j).1 ?_
  rintro ⟨_, m⟩ ((⟨a, rfl⟩ | ⟨l, rfl⟩) | rfl | rfl)
  exacts [DFunLike.congr_fun k a, congrFun f l, i _ N (Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.2 A.fin.2.2.1.ne'))) (by simp),
    i _ _ (aux_eq_lem_4542 A) (by rw [eval_eq_of_ring_hom_lem_7, eval_eq_of_ring_hom_lem_7, k, f])]
include A
theorem of_ring_hom_complex_lem_60 (m : b ∈ S) (n : b ≠ 0) (e : T = aux_sym_7481 S b m) (le : S ≤ T) {ε : T →+* ℂ} (h : W.aux_sym_3628 y (ε.comp (inclusion le))) : W.aux_sym_3628 y ε := by
  subst e
  rintro ⟨a, k, f⟩
  have u : ε ⟨b, le m⟩ ^ k ≠ 0 := pow_ne_zero _ ((IsUnit.of_mul_eq_one ⟨_, aux_mem_lem_368 m⟩ (Subtype.ext (mul_inv_cancel₀ n))).map ε).ne_zero
  have := A.aux_decl_448 (h ⟨_, f⟩) ((h ⟨b, m⟩).pow k) u
  rwa [mul_div_cancel_left₀ _ (pow_ne_zero _ n), show (ε.comp (inclusion le)) ⟨_, f⟩ = ε ⟨b, le m⟩ ^ k * ε ⟨a, k, f⟩ by
    rw [← map_pow, ← map_mul]; rfl, show (ε.comp (inclusion le)) ⟨b, m⟩ = ε ⟨b, le m⟩ from rfl, mul_div_cancel_left₀ _ u] at this
theorem aux_injective_lem_35 (aux_sym_3403 : matrixRingHomDef_5) (δ : W.AuxStruct249 v M R) : Function.Injective δ.lam := (injective_iff_map_eq_zero _).2 fun a h => by
  have e := (iff_of_ring_hom_lem_7 A aux_sym_3403 _).2 δ.aux_sym_8942.aux_sym_4369
  have q := (aux_sym_3403 _ _ _ e).2.2.2.1 R δ.lam
  have := δ.aux_sym_8744.2.1
  simpa using q.2 0 (q.1.1 δ.aux_sym_8744.1) ⟨e, inferInstance, aux_lem_8145⟩ ⟨δ.aux_sym_8744.1, this, aux_lem_8145⟩ a (h ▸ dvd_zero _)
variable (P : W.AuxNs635 N v)
include P
theorem of_ideal_ring_hom_lem_17 (δ : W.AuxStruct249 v M R) (ξ : R →+* Q) {I : Ideal Q} (h : (p : Q) ∈ I) (h' : ∀ a ∈ I, IsUnit (1 + a)) (a : 𝓞 K)
    (u : IsUnit (aux_sym_9048 A v.V a)) : IsUnit ((ξ.comp δ.φ).comp (aux_sym_9174 A _) a) := by
  have := A.fin.1
  have : NumberField K := {}
  have := (Ideal.Quotient.isDomain_iff_prime _).1 δ.aux_sym_8744.2.2
  obtain ⟨x, y, e⟩ := δ.pt
  obtain ⟨c, i, m, f⟩ := ((Ideal.comap_isPrime (δ.φ.comp (aux_sym_9174 A _)) (Ideal.span {(p : R)})).isMaximal fun z =>
    Nat.cast_ne_zero.2 P.pr.1.ne_zero (z.le (show (p : 𝓞 K) ∈ _ from by
      rw [Ideal.mem_comap, map_natCast]; exact Ideal.mem_span_singleton_self _))).exists_inv (x := a) fun m => by
    have := map_dvd x (Ideal.mem_span_singleton.1 m)
    rw [map_natCast, show x (δ.φ.comp (aux_sym_9174 A _) a) = aux_sym_9048 A v.V a from Subtype.ext ((e _).aux_lem_361 (A.aux_lem_10138 e.aux_sym_208 a))] at this
    exact v.lt.ne ((v.V.valuation_eq_one_iff p).1 (isUnit_of_dvd_unit this u))
  have := h' _ (neg_mem (I.mem_of_dvd (map_dvd ξ (Ideal.mem_span_singleton.1 m)) ((map_natCast ξ p).symm ▸ h)))
  rw [show 1 + -ξ (δ.φ.comp (aux_sym_9174 A _) i) = (ξ.comp δ.φ).comp (aux_sym_9174 A _) (c * a) by rw [eq_sub_of_add_eq f, map_sub, map_one, sub_eq_add_neg]; rfl,
    map_mul] at this
  exact isUnit_of_mul_isUnit_right this
theorem eq_of_ideal_ring_hom_lem_16 (h : IsHausdorff (Ideal.span {(p : Q)}) Q) {μ ν : 𝓞 K →+* Q} (e : ∀ a, IsUnit (aux_sym_9048 A v.V a) → IsUnit (μ a))
    (e' : ∀ a, IsUnit (aux_sym_9048 A v.V a) → IsUnit (ν a)) : μ = ν := RingHom.ext fun a => sub_eq_zero.1 (aux_lem_465 h fun k => by
  have := A.fin.1
  have : NumberField K := {}
  obtain ⟨z, m⟩ := approx P k _ (a : K).2 (aux_sym_9048 A v.V a).2
  obtain ⟨c, b, u, f⟩ := den (algebraMap K ℂ) (aux_sym_9048 A v.V) (fun _ => rfl) P.pr.1.ne_zero v.lt ((a - z) / p ^ k) (by simpa using m)
  have p0 : (p : K) ≠ 0 := Nat.cast_ne_zero.2 P.pr.1.ne_zero
  have g : (p : 𝓞 K) ^ k ∣ c * (a - z) := ⟨b, RingOfIntegers.ext (by
    simp only [map_mul, map_sub, map_pow, map_natCast, map_intCast]
    rw [← show algebraMap _ K c * _ = algebraMap _ K b from f]; field_simp)⟩
  have q : ∀ μ : 𝓞 K →+* Q, IsUnit (μ c) → (p : Q) ^ k ∣ μ a - z := fun μ u => u.dvd_mul_left.1 (by simpa using map_dvd μ g)
  simpa using dvd_sub (q μ (e c u)) (q ν (e' c u)))
omit A P in
theorem aux_sym_347 (aux_sym_3403 : matrixRingHomDef_5) (aux_sym_1508 : auxDef_13631) (glue : auxDef_9209) (push : auxDef_11580) (aux_sym_10180 : auxDef_2223) (aux_sym_8472 : auxDef_5913) (pt : AuxNs189) (reg : auxDef_9754) : auxDef_11671 := by
  refine fun D C s K W l H N A p _ v P M R _ δ M' R' _ δ' => ⟨fun B _ I ξ aux_sym_444 aux_sym_7635 aux_sym_4725 aux_sym_5959 aux_sym_6145 h => ?_, fun d α η' x y k e h f a a' => ?_⟩
  · have e := A.aux_eq_lem_14319 δ.aux_sym_8942.le δ'.j
    have n := A.aux_ne_zero_lem_551 (j' := δ'.j) aux_lem_5485 (A.aux_sym_1398 δ.j)
    have r := aux_lem_32897 A P δ.aux_sym_8942 δ'.j
    have aux_sym_2730 := eq_of_ideal_ring_hom_lem_16 A P aux_sym_6145 (of_ideal_ring_hom_lem_17 A P δ ξ aux_sym_4725 aux_sym_5959) (of_ideal_ring_hom_lem_17 A P δ' aux_sym_444 aux_sym_4725 aux_sym_5959)
    have c : ∀ l, aux_sym_444 (δ'.φ (aux_sym_5059 A _ (W.i δ.j))) * ξ (δ.φ (aux_sym_5059 A _ l)) = aux_sym_444 (δ'.φ (aux_sym_5059 A _ l)) := fun l => by
      rw [mul_comm, h l _ _ 1 (aux_sym_5059 A _ l) _ rfl (div_self (A.aux_sym_1398 δ.j)).symm rfl rfl, map_one, map_one, one_mul]
    obtain ⟨ε, hε⟩ := ring_hom_eq_lem_9 _ n e le_sup_left (ξ.comp δ.lam) (by
      obtain ⟨m, q⟩ := A.aux_sym_5205 δ'.j
      have := (IsUnit.of_mul_eq_one _ (aux_eq_lem_4542 A)).map (aux_sym_444.comp δ'.φ)
      rw [eval_eq_of_ring_hom_lem_7, ← aux_sym_2730, show aux_sym_444.comp δ'.φ ∘ aux_sym_5059 A _ = _ from funext fun l => (c l).symm, q] at this
      exact (eval_eq_of_ring_hom_lem_7 A (ξ.comp δ.φ)).symm ▸ isUnit_of_mul_isUnit_right this : IsUnit (ξ.comp δ.φ (aux_decl_254 A _ _)))
    have g : ∀ a, ε (inclusion r.le a) = ξ (δ.φ a) := fun a => DFunLike.congr_fun hε (inclusion δ.aux_sym_8942.le a)
    have w : ε.comp (inclusion le_sup_right) = aux_sym_444.comp δ'.φ := eq_of_ring_hom_lem_439 A (RingHom.ext fun a => (g (aux_sym_9174 A _ a)).trans (DFunLike.congr_fun aux_sym_2730 a)) (funext fun l => by
      have := c (W.i δ'.j)
      rw [show aux_sym_5059 A δ'.j (W.i δ'.j) = 1 from Subtype.ext (div_self (A.aux_sym_1398 _)), map_one, map_one, ← g] at this
      refine ((one_mul _).symm.trans ?_).trans (c l)
      rw [← this, mul_assoc, ← g]
      exact congrArg _ ((ε.map_mul _ _).symm.trans (congrArg ε (Subtype.ext (aux_sym_2407 (A.aux_sym_1398 _) _)))))
    obtain ⟨Q₁, _, η₁, μ, ζ₁, g1, e1, rfl, rfl, -⟩ := push _ R _ δ.aux_sym_8744.1 p _ _ B δ.lam _ I ξ ε P.pr.1 (aux_lem_30390 _ n e le_sup_left) aux_sym_7635 aux_sym_4725 aux_sym_5959 hε.symm
    obtain ⟨Q, _, η₂, η', ζ, g2, e2, rfl, rfl, -⟩ := push _ Q₁ _ g1.1 p _ _ B (μ.comp (inclusion le_sup_right)) δ'.φ I ζ₁ aux_sym_444 P.pr.1
      ((iff_of_ring_hom_lem_7 A aux_sym_3403 _).1 δ'.aux_sym_8744.1) aux_sym_7635 aux_sym_4725 aux_sym_5959 w
    have aux_sym_7858 : ∀ a, η₂ (η₁ (δ.lam a)) = η₂ (μ (inclusion le_sup_left a)) := fun a => congrArg η₂ (DFunLike.congr_fun e1 a)
    have aux_sym_755 : (η₂.comp η₁).comp δ.φ = (η₂.comp μ).comp (inclusion r.le) := RingHom.ext fun a => aux_sym_7858 _
    obtain ⟨x, y, t, -⟩ := up δ A P aux_sym_10180 pt (η₂.comp η₁) g2 1 (aux_sym_7175 g2)
    have cc := fun a b => (reg D C s K W l H N A δ.j δ.j).2.1 1 (one_mem _) a b
    rw [Units.val_one, aux_sym_1308, sup_idem] at cc
    exact ⟨Q, _, ⟨δ.j, _, r, δ.aux_sym_1175, η₂.comp μ, _, aux_sym_755 ▸ g2, aux_sym_755 ▸ aux_lem_110 δ.iso _, x, y, of_ring_hom_complex_lem_60 A _ n e le_sup_left fun a =>
      (congrArg (aux_sym_5049 v x) (aux_sym_7858 a)) ▸ t a⟩, η₂.comp η₁, η', ζ, ⟨⟨1, aux_lem_5485⟩, fun a => ⟨(A.aux_eq_lem_9181 a.1).symm ▸ le_sup_left (a := δ.S) a.2,
        (aux_sym_7858 a).trans (congrArg (η₂.comp μ) (Subtype.ext (A.aux_eq_lem_9181 a.1).symm))⟩, fun a b => (cc a b).imp (r.le ·) (r.le ·)⟩, rfl, rfl,
      fun a b f => (DFunLike.congr_fun e2 a).symm.trans (congrArg (η₂.comp μ) (Subtype.ext f)), rfl, rfl⟩
  · have r := aux_lem_19681 A P aux_sym_3403 aux_sym_1508 glue aux_sym_8472 k h δ.aux_sym_8942 e δ'.aux_sym_8942
    obtain ⟨le, n1, aux_sym_6544, aux_sym_1186⟩ := aux_le_lem_6336 (α := α) A aux_sym_3403 δ'.aux_sym_8942
    let μ := (η'.comp δ'.lam).comp (aux_sym δ'.S (W.π α : W.F →+* W.F)).symm.toRingHom
    have a2 : W.aux_sym_3628 y ((aux_sym_5049 v x).comp μ) := fun b => by rw [← eq_of_ring_hom_lem_357 b]; exact (A.pull d α k y a.aux_sym_208 _ _).2 (a' _)
    have t := aux_sym_9066 a.aux_sym_208 (sup_le a.le a2.le)
    have := δ.aux_sym_8744.2.1
    obtain ⟨ν, e1, e2⟩ := (glue _ _ _ _ h.1 le n1 aux_sym_6544 (aux_lem_6250 A aux_sym_3403 aux_sym_1508 k h δ.aux_sym_8942) aux_sym_1186).2 R ℂ δ.lam μ (aux_sym_5049 v x) _ (aux_injective_lem_35 A aux_sym_3403 δ)
      (RingHom.ext (by
        rintro ⟨_, b, m, rfl⟩
        exact (f ⟨b, m⟩ _ rfl).symm.trans (congrArg (η'.comp δ'.lam) ((aux_sym δ'.S _).symm_apply_apply ⟨b, δ'.aux_sym_8942.le m⟩).symm)))
      (a.aux_lem_361 (t.aux_sym_81 _)) (a2.aux_lem_361 (t.aux_sym_81 _))
    have aux_sym_7858 : δ.φ = ν.comp (inclusion r.le) := RingHom.ext fun a => (DFunLike.congr_fun e1 _).symm
    have t' : W.aux_sym_3628 y ((aux_sym_5049 v x).comp ν) := aux_sym_3628.aux_decl_213 (by rw [RingHom.comp_assoc, e1]; exact a) (by rw [RingHom.comp_assoc, e2]; exact a2)
    have le' : δ.S ≤ δ.S ⊔ W.pS α δ'.S := le_sup_left
    exact ⟨⟨δ.j, _, r, δ.aux_sym_1175, ν, δ.g, aux_sym_7858 ▸ δ.aux_sym_8744, aux_sym_7858 ▸ δ.iso, x, y, t'⟩, ⟨⟨d, k⟩, fun b => ⟨le_sup_right (a := δ.S) ⟨b, b.2, rfl⟩,
      (congrArg (η'.comp δ'.lam) ((aux_sym δ'.S _).symm_apply_apply b).symm).trans (DFunLike.congr_fun e2 (aux_sym δ'.S _ b)).symm⟩,
      fun a b => (h.2 a b).imp (le' ·) (le' ·)⟩, t', fun _ _ _ _ _ _ m => ⟨m.1, fun a => let ⟨b, c⟩ := m.2.1 a
        ⟨le' b, c.trans (DFunLike.congr_fun e1 _).symm⟩, fun a b => (m.2.2 a b).imp (le' ·) (le' ·)⟩⟩
end aux_sym_6671.aux_sym_2206.aux_sym_9640
