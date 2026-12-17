import Proofs.NumberField.NumberFieldDerivationMvpoly63
import Proofs.Polynomial.PolyLinearMapIdealEq

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2206.AuxNs6461
open Matrix MvPolynomial NumberField aux_sym_6671.AuxNs6498 Subring aux_sym_1752 AuxNs6506
variable {D : AuxStruct54} {C : D.AuxNs171} {s : AuxNs38} {K : aux_sym_6424} {W : aux_sym_1752 D C s K} {p : ℕ} [hp : Fact p.Prime] {v : aux_sym_360 p} {𝓗 : Set (aux_sym_5046 D.n ℚ)}
  {l N e M M' : ℕ} {H : aux_sym_7836.AuxNs4060 s.N l} {R R' U B Z : Type} [CommRing R] [CommRing R'] [CommRing U] [CommRing B] [CommRing Z]
  {δ : W.AuxStruct249 v M R} {a : AuxStruct121 v C s M} {ι₀ : R →+* a.R} {δ' : W.AuxStruct249 v M' R'} {x : a.R →+* v.V} {y : aux_sym_3583 D.n ℝ}
  {E : Matrix (Fin s.N) (Fin D.n) ℂ} {i : Fin (C.r 3)} {f : Fin (C.r 3) → a.R}

theorem aux_decl_220 {k : Type} [Field k] [CharZero k] : IsUnit (p : k) := (Nat.cast_ne_zero.2 hp.out.ne_zero).isUnit
theorem aux_lem_25522 (h : ∀ r, ¬ (p : a.R) ∣ r → ∃ x y E, a.aux_sym_7508 x y E ∧ IsUnit (x r)) (k : ℕ) (r)
    (u : ∀ x y E, a.aux_sym_7508 x y E → (x r : ℂ) / p ^ k ∈ v.V) : (p : a.R) ^ k ∣ r := by
  have p0 : (p : ℂ) ≠ 0 := aux_decl_220.ne_zero
  induction k generalizing r with
  | zero => simp
  | succ k ih =>
    obtain ⟨r, rfl⟩ : (p : a.R) ∣ r := by_contra fun n => by
      obtain ⟨x, y, E, o, i⟩ := h r n
      rw [show x r = p * (p ^ k * ⟨_, u x y E o⟩) from Subtype.ext (by simp; field_simp; ring)] at i
      exact v.lt.ne ((v.V.valuation_eq_one_iff _).1 (isUnit_of_mul_isUnit_left i))
    exact pow_succ' (p : a.R) k ▸ mul_dvd_mul_left _ (ih r fun x y E o => by convert u x y E o using 1; simp; field_simp; ring)
omit hp in
theorem complex_mem_lem_68 (b : 𝓞 K) : ((b : K) : ℂ) ∈ v.V :=
  let ⟨w, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((b.isIntegral_coe.map K.val.toRingHom.toIntAlgHom).tower_top (A := v.V))
  (show w.1 = (b : K) from e) ▸ w.2
theorem aux_lem_26860 (hs : AuxNs346 a δ ι₀) (o : a.aux_sym_7508 x y E) : W.aux_sym_3628 y ((aux_sym_5049 v (x.comp ι₀)).comp δ.φ) := ((hs.on x y E).1 o).1.aux_sym_81 δ.aux_sym_8942.le
variable (A : W.AuxNs5052 H N)
theorem complex_eq_lem_135 (hs : AuxNs346 a δ ι₀) (o : a.aux_sym_7508 x y E) (b : 𝓞 K) : (x (ι₀ (δ.φ (aux_sym_9174 A _ b))) : ℂ) = (b : K) :=
  (aux_lem_26860 hs o _).aux_lem_361 (A.aux_lem_10138 (aux_lem_26860 hs o).aux_sym_208 b)
theorem aux_sym_6124 (hf : ∀ l, f l * ι₀ (δ.φ (aux_sym_5059 A _ i)) = ι₀ (δ.φ (aux_sym_5059 A _ l))) : f (W.i δ.j) * ι₀ (δ.φ (aux_sym_5059 A _ i)) = 1 := by
  rw [hf, aux_eq_lem_13871, map_one, map_one]
theorem of_ring_hom_lem_109 {b : AuxStruct121 v C s 3} {ι : R →+* b.R} {f : Fin (C.r 3) → b.R} (hf : ∀ l, f l * ι (δ.φ (aux_sym_5059 A _ i)) = ι (δ.φ (aux_sym_5059 A _ l))) (r : R) :
    ringHomSubringDef_3 b f (ι r) := fun F _ _ z => by
  set L := Subring.closure (z '' (Set.range f ∪ {c | ∀ i, b.d i c = 0}))
  let k : Subfield F := { (Subalgebra.algebraicClosure L F).toSubring with inv_mem' := fun _ h => IsAlgebraic.inv h }
  have aux_sym_1850 : ∀ a c, a * c = 1 → z c ∈ k → z a ∈ k := fun a c u w =>
    eq_inv_of_mul_eq_one_left (by rw [← map_mul, u, map_one] : z a * z c = 1) ▸ inv_mem w
  have aux_sym_3939 : ∀ l, z (f l) ∈ k := fun l => isAlgebraic_algebraMap (⟨_, subset_closure ⟨_, .inl ⟨l, rfl⟩, rfl⟩⟩ : L)
  have m := mem_of_subring_lem_22 A (T := k.toSubring.comap ((z.comp ι).comp δ.φ)) (fun a c u => aux_sym_1850 _ _ (by rw [← map_mul, ← map_mul, u, map_one, map_one]))
    (fun a => (a.isIntegral.map_of_comp_eq (Int.castRingHom L) (((z.comp ι).comp δ.φ).comp (aux_sym_9174 A _)) (RingHom.ext_int _ _)).isAlgebraic)
    fun l => show z _ ∈ k from hf l ▸ map_mul z _ _ ▸ mul_mem (aux_sym_3939 l) (aux_sym_1850 _ _ (by rw [mul_comm, hf, aux_eq_lem_13871, map_one, map_one]) (aux_sym_3939 _))
  have : Algebra.IsAlgebraic L (Subalgebra.algebraicClosure L F) := ⟨fun x => (isAlgebraic_algHom_iff (Subalgebra.val _) Subtype.val_injective).1 x.2⟩
  exact IsIntegral.trans_isAlgebraic L (S := Subalgebra.algebraicClosure L F) (of_ring_hom_subfield_lem_3 δ.aux_sym_8744.1 (z.comp ι) k
    (fun _ => eval₂_mem (s := k.toSubring.comap (z.comp ι)) (fun _ _ => intCast_mem _ _) fun _ => m _) r)
variable (V : W.AuxNs635 N v) (sat : auxDef_6004) (hs : AuxNs346 a δ ι₀)
include V sat hs
theorem aux_lem_1538 {b : 𝓞 K} (h : v.V.valuation (b : K) = 1) : IsUnit (ι₀ (δ.φ (aux_sym_9174 A _ b))) := by
  have := a.aux_sym_7045
  have n : ((b : K) : ℂ) ≠ 0 := fun e => by simp [e] at h
  obtain ⟨z, u⟩ := V.pr.2.2.2 _ (inv_mem (b : K).2) ((v.V.valuation_le_one_iff _).1 (by simp [h]))
  refine isUnit_of_mul_isUnit_left (y := z) (Ideal.isUnit_of_sub_one_mem_jacobson_bot _ (IsAdicComplete.le_jacobson_bot
    (Ideal.span {(p : a.R)}) (Ideal.mem_span_singleton.2 (pow_one (p : a.R) ▸ aux_lem_25522 (sat _ _ _ _ W _ H N A p v V M R δ a ι₀ hs).1 1 _
      fun x y E o => ?_))))
  convert neg_mem (mul_mem (complex_mem_lem_68 b) u) using 1
  simp [-RingHom.coe_comp, complex_eq_lem_135 A hs o]; field_simp; ring
theorem of_ring_hom_complex_lem_45 {b : 𝓞 K} {z : ℤ} {k : ℕ} (u : (((b : K) : ℂ) - z) / p ^ k ∈ v.V) (ξ : a.R →+* Z) :
    (p : Z) ^ k ∣ ξ (ι₀ (δ.φ (aux_sym_9174 A _ b))) - z := by
  simpa using map_dvd ξ (aux_lem_25522 (sat _ _ _ _ W _ H N A p v V M R δ a ι₀ hs).1 k (ι₀ (δ.φ (aux_sym_9174 A _ b)) - z) fun x y E o => by
    simpa [-RingHom.coe_comp, complex_eq_lem_135 A hs o] using u)
omit V sat hs

variable [Algebra B U] [IsLocalization.Away (p : B) U] {Q : Subring (𝓗 → W.F)} {μ : ↥(W.S δ.j ⊔ aux_sym_2745 W.F (ringHomSubringComplexDef v)) →+* Q} {G : Fin (C.r 3) → Q}
  {ι : a.R →+* B} {η : Q →+* U} {g : Fin (C.r 3) → B} {w : U}
omit hp in
variable (U) in
theorem aux_sym_4565 (x : B →+* Z) (u : IsUnit (p : Z)) : ∃ z : U →+* Z, ∀ b, z (algebraMap B U b) = x b :=
  ⟨_, IsLocalization.Away.lift_eq (p : B) (map_natCast x p ▸ u)⟩
variable (ι η) in
def aux_sym_7508 (x : B →+* v.V) (y : aux_sym_3583 D.n ℝ) (β : aux_sym_5046 D.n ℚ) : Prop := (∃ E, a.aux_sym_7508 (x.comp ι) y E) ∧ ∃ (h : β ∈ 𝓗) (z : U →+* ℂ),
  (∀ b, z (algebraMap B U b) = x b) ∧ ∀ q : Q, W.aux_sym_9184 y (q.1 ⟨β, h⟩) (z (η q))
variable (T : aux_sym_1097 Q μ G) (sq : ∀ r, η (μ (inclusion le_sup_left r)) = algebraMap B U (ι (ι₀ (δ.φ r))))
  (hg : ∀ l, algebraMap B U (g l) = w * η (G l))
include T sq hg
theorem aux_lem_18646 {Y o m e₀} (aux_sym_3262 : W.aux_sym_6097 (T := Y) o m e₀) (hf : ∀ l, f l * ι₀ (δ.φ (aux_sym_5059 A _ i)) = ι₀ (δ.φ (aux_sym_5059 A _ l))) :
    ringHomComplexDef_18 a ι (aux_sym_7508 ι η) g o m e₀ f := by
  rintro x y β I τ ϑ ⟨-, b, z, hz, ev⟩ aux_sym_1771 cc h j l
  obtain ⟨τ', t1, t2⟩ := aux_sym_3262 y τ aux_sym_1771.2.2.1
  have := NoZeroDivisors.to_isDomain (AuxNs64.AuxNs30 Y ℂ)
  obtain ⟨z0, aux_sym_9222⟩ := t2 _ (A.aux_ne_zero_lem_1060 (j := δ.j) (ev 1).1 fun r u => (T.mu (inclusion le_sup_left ⟨r, u⟩) _ ▸ ev _ :).aux_sym_208)
  obtain ⟨θ, k⟩ := aux_sym_4565 U ϑ (map_natCast (algebraMap ℂ (AuxNs64.AuxNs30 Y ℂ)) p ▸ aux_decl_220.map _)
  let χ : Q →+* W.L (o.pr y) := ((Pi.evalRingHom _ (⟨_, b⟩ : 𝓗)).comp Q.subtype).codRestrict _ fun q => (ev q).aux_sym_208
  have c : ∀ q, MvPowerSeries.constantCoeff (θ.comp η q) = MvPowerSeries.constantCoeff (τ'.comp χ q) := fun q =>
    (RingHom.congr_fun (IsLocalization.ringHom_ext (.powers (p : B)) (j := MvPowerSeries.constantCoeff.comp θ) (k := z)
      (RingHom.ext fun r => ((congrArg _ (k r)).trans (cc r)).trans (hz r).symm)) _).trans ((t1 _).trans (ev q).2.2).symm
  have al : ∀ r O, r.1 ∈ aux_sym_2745 W.F O → (θ.comp η).comp μ r = (τ'.comp χ).comp μ r := fun r O u => aux_lem_17685 (ε := MvPowerSeries.constantCoeff)
    (fun _ => rfl) (of_subring_lem_17 u) (c _)
  have key := RingHom.congr_fun (AuxNs462.T.eq_of_ideal_ring_hom_lem_7 T.aux_sym_4369.1 _ (RingHom.ker_ne_top MvPowerSeries.constantCoeff) (θ.comp η) (τ'.comp χ)
    (aux_eq_lem_10947 (eq_of_ring_hom_lem_400 A (fun r => al _ _ (A.mem_of_complex_lem_155 ⊤ r)) fun l => mul_right_cancel₀ (b := τ (m.z (e₀ (W.i δ.j))))
      (fun e => z0 ((aux_sym_1771.2.2.1 _).symm.trans (e ▸ map_zero _))) ?_) (RingHom.ext fun r => al _ _ r.2))
    fun q => (RingHom.sub_mem_ker_iff _).2 (c q))
  · rw [← k, ← k, hg, hg, map_mul, map_mul, ← aux_sym_9222 β l (χ (G l)) (T.g l _), ← aux_sym_9222 β j (χ (G j)) (T.g j _), show θ (η (G j)) = τ' _ from key _,
      show θ (η (G l)) = τ' _ from key _]
    ring
  refine Eq.trans ?_ (aux_sym_9222 1 l _ ((T.mu _ _).trans (by rw [map_one]; rfl))).symm
  rw [show ((θ.comp η).comp μ).comp _ _ = _ from (congrArg θ (sq _)).trans (k _), ← hf, map_mul, map_mul, mul_right_comm, h, mul_right_comm,
    ← map_mul, ← map_mul, aux_sym_6124 A hf]
  simp
variable (t : Stab v C e 𝓗) (aux_sym_4892 : IsUnit w)
include V sat hs t aux_sym_4892
include A in
theorem ne_zero_of_ring_hom_lem_11 (aux_sym_6101 : ringHomSubringDef_5) (k : Type) [Field k] [CharZero k] (O : ValuationSubring k) (x : B →+* O) :
    ∃ T ∈ C.𝒯 3, ∀ l ∈ T, x (g l) ≠ 0 ∧ ∀ l', x (g l) ∣ x (g l') := by
  obtain ⟨z, hz⟩ := aux_sym_4565 (p := p) U (O.subtype.comp x) aux_decl_220
  obtain ⟨β, b⟩ := T.pr _ (RingHom.ker_isPrime (z.comp η))
  let pr := ((Pi.evalRingHom _ β).comp Q.subtype).rangeRestrict
  obtain ⟨ζ, k⟩ : ∃ ζ : _ →+* k, ∀ q, ζ (pr q) = z (η q) := ⟨pr.liftOfSurjective (RingHom.rangeRestrict_surjective _)
    ⟨z.comp η, fun q u => b q (congrArg Subtype.val u)⟩, RingHom.liftOfRightInverse_comp_apply _ _ _ _⟩
  have r : ∀ c (r : W.S δ.j), c.1 = r.1 → ζ c = x (ι (ι₀ (δ.φ r))) := fun c r u => (congrArg ζ (show c = pr (μ (inclusion le_sup_left r)) from
    Subtype.ext (u.trans (T.mu (inclusion le_sup_left r) β).symm))).trans ((k _).trans ((congrArg z (sq r)).trans (hz _)))
  obtain ⟨S, m, h⟩ := aux_sym_6101 _ _ _ _ W _ H N A p v V δ.j _ β _ (pr ∘ G) _ (t _ β.2).1 (fun c u => ⟨_, T.mu (inclusion le_sup_left ⟨c, u⟩) β⟩)
    (fun l => (T.g l β).trans (div_eq_inv_mul _ _)) _ O ζ (fun c u => r c ⟨_, u⟩ rfl ▸ Subtype.prop _)
    (fun c b u n => r c (aux_sym_9174 A _ b) u ▸ (O.valuation_eq_one_iff _).1 (((aux_lem_1538 A V sat hs n).map ι).map x)) (by_contra fun n =>
      RingHom.ker_ne_top (ζ.comp pr) (top_le_iff.1 (T.sp.ge.trans (Ideal.span_le.2 (Set.range_subset_iff.2 fun l => by_contra fun u => n ⟨l, u⟩)))))
  have e : ∀ l, (x (g l) : _) = z w * ζ ((pr ∘ G) l) := fun l => (hz _).symm.trans (by rw [hg, map_mul, ← k]; rfl)
  refine ⟨S, m, fun l u => ⟨fun n => mul_ne_zero (aux_sym_4892.map z).ne_zero (h l u).1 ((e l).symm.trans (congrArg _ n)),
    fun l' => ⟨⟨_, (h l u).2 l'⟩, Subtype.ext ((e l').trans (Eq.trans ?_ (congrArg (· * _) (e l).symm)))⟩⟩⟩
  rw [mul_assoc, mul_div_cancel₀ _ (h l u).1]
theorem aux_lem_1928 (aux_sym_5310 : derivationRingHomDef_4) {δ' : W.AuxStruct249 v 3 R'} {b : AuxStruct121 v C s 3} {ι₁ : R' →+* b.R} (hb : AuxNs346 b δ' ι₁) {f : Fin (C.r 3) → b.R}
    (hf : ∀ l, f l * ι₁ (δ'.φ (aux_sym_5059 A _ i)) = ι₁ (δ'.φ (aux_sym_5059 A _ l))) : derivationIdealRingHomDef_5 a b ι (aux_sym_7508 ι η) g i f := by
  obtain ⟨Y, _, lam, φ', d, c, h⟩ := aux_sym_7115 (j' := δ'.j) A t T
  obtain ⟨Z, _, i₁, i₂, -, top, -, -, un, -⟩ := aux_sym_5310 ℤ U R' (Int.castRingHom U) (Int.castRingHom R')
  obtain ⟨m, hm⟩ := h.ext Z (i₁.comp η) (i₂.comp δ'.φ)
  obtain ⟨n, u, o, eq⟩ := aux_decl_828 top (δ'.g.map i₂ * m * δ.g⁻¹.map (((i₁.comp (algebraMap B U)).comp ι).comp ι₀))
  obtain ⟨⟨_, k, rfl⟩, hu⟩ := IsLocalization.exist_integer_multiples_of_finite (.powers (p : B)) u
  choose u' hu using hu
  replace hu : ∀ i, algebraMap B U (u' i) = p ^ k * u i := fun i => (hu i).trans (by simp [Algebra.smul_def])
  have core : ∀ (S : Type) [CommRing S] (x : B →+* S) (z : U →+* S) (ψ : R' →+* S), (∀ b, z (algebraMap B U b) = x b) →
      (∀ l, z (η (G l)) = z (η (G (W.i δ'.j))) * ψ (δ'.φ (aux_sym_5059 A _ l))) → (∀ c, x (ι (ι₀ (δ.φ (aux_sym_9174 A _ c)))) = ψ (δ'.φ (aux_sym_9174 A _ c))) →
      ∃ β : Y →+* S, β.comp lam = z.comp η ∧ β.comp φ' = ψ.comp δ'.φ ∧ ∑ i, x (u' i) • (o i).map ψ =
        (p : S) ^ k • (δ'.g.map ψ * c.map β * (δ.g.map ((x.comp ι).comp ι₀))⁻¹) := fun S _ x z ψ hz h1 h2 => by
    obtain ⟨Λ, rfl, rfl⟩ := un S z ψ (RingHom.ext_int _ _)
    obtain rfl : (Λ.comp i₁).comp (algebraMap B U) = x := RingHom.ext hz
    obtain ⟨β, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := hm _ Λ h1 fun c => (congrArg (Λ.comp i₁) (sq _)).trans (h2 c)
    refine ⟨β, aux_sym_8407, aux_sym_6691, ?_⟩
    have := congrArg (·.map Λ) eq
    simp only [Matrix.map_mul] at this
    rw [aux_sym_5404, ← aux_lem_25977 _ δ.iso.1.1]
    exact Eq.trans (Matrix.ext fun _ _ => by simp [Matrix.sum_apply, hu, Finset.mul_sum, mul_assoc]) (congrArg _ this.symm)
  refine ⟨k, n, u', fun i => (o i).map ι₁, ⟨fun _ _ _ => of_ring_hom_lem_109 A hf _, fun j => (hb.t j).1 ▸ of_ring_hom_lem_109 A hf _⟩, ?_, ?_⟩
  · rintro x ψ y β E E' ⟨-, hβ, z, hz, ev⟩ on aux_sym_10396
    have p1 := aux_lem_26860 hs on
    have p2 := aux_lem_26860 hb aux_sym_10396
    obtain ⟨c₀, c1, c2⟩ := (A.hk _ _ _ _ (t _ hβ).1).2 y p1.aux_sym_208 p1.le p2.le
    obtain ⟨γ, aux_sym_8407, -, aux_sym_5404⟩ := core ℂ (aux_sym_5049 v x) z (aux_sym_5049 v (ψ.comp ι₁)) hz (fun l => (ev _).aux_lem_361 (aux_lem_20436 (j' := δ'.j) A t T ⟨β, hβ⟩ l ▸
      (ev _).mul ((A.pull _ _ (t _ hβ).1 y p1.aux_sym_208 _ _).2 (p2 _)))) fun c => (complex_eq_lem_135 A hs on c).trans (complex_eq_lem_135 A hb aux_sym_10396 c).symm
    obtain rfl : c.map γ = c₀ := Matrix.ext fun a b => h.ev y ⟨β, hβ⟩ γ a b _ (fun q => (RingHom.congr_fun aux_sym_8407 q : γ _ = z _) ▸ ev q) (c1 a b)
    rw [show Matrix.map _ (fun z : v.V => (z : ℂ)) = _ from Eq.trans (Matrix.ext fun _ _ => by simp [Matrix.sum_apply]) aux_sym_5404,
      ((hs.on _ _ _).1 on).2, ((hb.on _ _ _).1 aux_sym_10396).2, Matrix.mul_assoc, c2, Matrix.smul_mul, Matrix.mul_assoc (_ * _), Matrix.mul_assoc]
    congr 3
    exact (nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 (aux_lem_29650 δ.iso.1 (aux_sym_5049 v ((x.comp ι).comp ι₀))).1)).symm
  rintro S _ x ψ aux_sym_5923 hh hx _ rfl
  let F := algebraMap S (Localization.Away (p : S))
  obtain ⟨z, hz⟩ := aux_sym_4565 U (F.comp x) (map_natCast F p ▸ IsLocalization.Away.algebraMap_isUnit _)
  have g1 : ∀ l, z (η (G l)) = z (η (G i)) * F.comp ψ (f l) := fun l => (aux_sym_4892.map z).mul_left_cancel (by
    rw [← mul_assoc, ← map_mul, ← map_mul, ← hg, ← hg, hz, hz]; exact (congrArg F (hx l)).trans (map_mul F _ _))
  obtain ⟨γ, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := core _ _ z ((F.comp ψ).comp ι₁) hz (fun l => by
      rw [g1 l, g1 (W.i _), RingHom.comp_apply _ ι₁, ← hf, mul_assoc, ← map_mul, mul_left_comm, aux_sym_6124 A hf, mul_one])
    fun c => congrArg F (sub_eq_zero.1 (aux_lem_465 hh fun k => let ⟨z, u⟩ := aux_lem_96 hp.out.ne_zero V.pr.2.2.2 (c : K).2 (complex_mem_lem_68 c) k
      sub_sub_sub_cancel_right _ _ (z : S) ▸ dvd_sub (of_ring_hom_complex_lem_45 A V sat hs u (x.comp ι)) (of_ring_hom_complex_lem_45 A V sat hb u ψ)))
  have aux_sym_3389 : γ.comp (lam.comp (μ.comp (inclusion le_sup_left))) = (((F.comp x).comp ι).comp ι₀).comp δ.φ := RingHom.ext fun r =>
    (RingHom.congr_fun aux_sym_8407 _).trans ((congrArg z (sq r)).trans (hz _))
  obtain ⟨m1, aux_sym_1112, aux_sym_9946⟩ := aux_sym_7961.P.aux_lem_32956 s _ _ _ _ _ _ _ _ d c γ _ _ (aux_lem_27144 (A.aux_sym_4369 _).2.2.1 (γ.comp φ')) h.mor (aux_sym_3389 ▸ aux_lem_29650 δ.iso.1 _)
    (aux_sym_6691 ▸ aux_lem_29650 δ'.iso.1 _)
  obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := aux_decl_16 (f := F) (c := ∑ i, x (u' i) • ((o i).map ι₁).map ψ) (k := (p : S) ^ k) (IsLocalization.injective _
    (Submonoid.powers_le.2 aux_sym_5923.mem_nonZeroDivisors)) (Eq.trans (Matrix.ext fun _ _ => by simp [Matrix.sum_apply])
      (aux_sym_5404.trans (by rw [map_pow, map_natCast])))
  refine ⟨aux_sym_5336 m1, aux_sym_5555 aux_sym_1112, fun d₀ => ?_⟩
  obtain ⟨d', r⟩ := aux_lem_33087 (R := Localization.Away (p : S)) d₀ p
  refine aux_sym_3657 d₀ d' _ _ r (by simp) ?_
  convert aux_sym_9946 d' _ _ (aux_sym_3389 ▸ aux_lem_21788 δ.aux_sym_8744.1 hs.t a.dt _ d') (aux_sym_6691 ▸ aux_lem_21788 δ'.aux_sym_8744.1 hb.t b.dt _ d') fun q => sub_eq_zero.1
    (h.aux_sym_1508 _ _ _ (aux_lem_15280 d' γ (.id _) _ d) (fun j => ?_) q) using 3
  · congr 1; ext; simp [F, r, Algebra.smul_def]
  · ext; simp [F, r, Algebra.smul_def]
  have := fun i => (h.mor.ext i).1 ((W.P δ.j).t j)
  simp only [RingHom.comp_apply, ((A.aux_sym_4369 _).2.1.dt _ _).1] at this
  simp [this, apply_ite]
omit T sq hg V hs t aux_sym_4892 hp
theorem aux_sym_4986 (aux_sym_8713 : finsetDef_40) (aux_sym_8472 : auxDef_5913) (reg : auxDef_9754) (aux_sym_868 : complexDef_492) (aux_sym_5310 : derivationRingHomDef_4) (aux_sym_10972 : derivationPolyRingHomDef) (pt : AuxNs189) (aux_sym_7045 : auxDef_13510) (aux_sym_5430 : idealLocalizationRingHomDef_5) (aux_sym_6101 : ringHomSubringDef_5) : aux_sym_2359 := by
  refine fun D C s K W l H N A p hp v V Y o m e₀ aux_sym_3262 => ⟨W.k, fun M e 𝓗 t a ⟨R, _, δ, ι₀, hs⟩ i f cf => ?_⟩
  obtain ⟨Q, μ, G, T⟩ := aux_sym_2003 (j := δ.j) A t V aux_sym_8713 aux_sym_8472 reg aux_sym_868 aux_sym_5310 aux_sym_10972 pt
  obtain ⟨-, -, aux_sym_7098, κ, aux_sym_9858, aux_sym_4813⟩ := sat _ _ _ _ W _ H N A p v V M R δ a ι₀ hs
  have hf := (aux_sym_7098 (aux_sym_5059 A _) fun _ => rfl).2 i f cf
  obtain ⟨U, _, ρ, η, sq, top, u1, aux_sym_8753, un, -⟩ := aux_sym_5310 _ _ _ κ μ
  obtain ⟨-, _, aux_sym_8152, ⟨ε, aux_sym_2758, -⟩, -⟩ := (aux_sym_7045 p _ R _ hp.out δ.aux_sym_8744).2 _ ι₀ hs.cp
  obtain ⟨B, ι, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, _⟩ := aux_sym_5430 p a.R U ρ a.aux_sym_6746 (have := δ.aux_sym_8744.2.2; (RingEquiv.ofBijective _ aux_sym_8152).symm.toMulEquiv.isDomain _)
    (letI := ε.toAlgebra; haveI : Algebra.FiniteType _ _ := of_ring_hom_lem_192 aux_sym_2758; Algebra.FiniteType.isNoetherianRing (MvPolynomial (Fin s.m) (ZMod p)) _)
    (u1 T.aux_sym_4369.1) (aux_sym_8753 T.aux_sym_4369.2)
  replace aux_sym_8407 : ∀ r, algebraMap B U (ι r) = ρ (algebraMap _ _ r) := RingHom.congr_fun aux_sym_8407
  have sq' : ∀ r, η (μ (inclusion le_sup_left r)) = algebraMap B U (ι (ι₀ (δ.φ r))) := fun r =>
    (RingHom.congr_fun sq _).symm.trans ((congrArg ρ (RingHom.congr_fun aux_sym_9858 r)).trans (aux_sym_8407 _).symm)
  obtain ⟨⟨_, k, rfl⟩, hg⟩ := IsLocalization.exist_integer_multiples_of_finite (.powers (p : B)) fun l => ι (f (W.i δ.j)) • η (G l)
  choose g hg using hg
  replace hg : ∀ l, algebraMap B U (g l) = algebraMap B U (p ^ k * ι (f (W.i δ.j))) * η (G l) := fun l =>
    (hg l).trans ((smul_smul _ _ _).trans (Algebra.smul_def _ _))
  have aux_sym_9199 := IsLocalization.Away.algebraMap_isUnit (S := U) (p : B)
  have aux_sym_4892 : IsUnit (algebraMap B U (p ^ k * ι (f (W.i δ.j)))) := by
    rw [map_mul, map_pow]; exact (aux_sym_9199.pow k).mul (((IsUnit.of_mul_eq_one _ (aux_sym_6124 A hf)).map ι).map _)
  refine ⟨B, _, ι, aux_sym_7508 ι η, k, g, ⟨aux_sym_6691, isRegular_iff_mem_nonZeroDivisors.2 (mem_nonZeroDivisors_iff_right.2 fun r u =>
    Subtype.ext (aux_sym_9199.mul_left_eq_zero.1 (congrArg Subtype.val u))), aux_sym_5404, aux_sym_9087, fun x y E on β hβ => ?_, fun x y E on => ?_, ?_,
    ne_zero_of_ring_hom_lem_11 A V sat hs T sq' hg t aux_sym_4892 aux_sym_6101⟩, aux_lem_18646 A T sq' hg aux_sym_3262 hf, fun b ⟨R', _, δ', ι₁, hb⟩ i' f' cf' => aux_lem_1928 A V sat hs T sq' hg t aux_sym_4892 aux_sym_5310 hb
      (((sat _ _ _ _ W _ H N A p v V 3 R' δ' b ι₁ hb).2.2.1 (aux_sym_5059 A _) fun _ => rfl).2 i' f' cf')⟩
  · have p1 := aux_lem_26860 hs on
    obtain ⟨z₀, h0⟩ := aux_sym_4565 (p := p) (Localization.Away (p : a.R)) (aux_sym_5049 v x) aux_decl_220
    have p2 := aux_sym_4813 x y E z₀ on (RingHom.ext h0)
    let χ : Q →+* W.L y := ((Pi.evalRingHom _ (⟨_, hβ⟩ : 𝓗)).comp Q.subtype).codRestrict _ fun q => (T.pt y p1.aux_sym_208 p1.le).1 q _
    obtain ⟨z, aux_sym_7014, aux_sym_619⟩ := un _ z₀ ((W.ev y).comp χ) (RingHom.ext fun r => (p2 r).aux_lem_361
      ((congrArg (W.aux_sym_9184 y · _) (T.mu r ⟨_, hβ⟩)).mp (aux_lem_15961 p1.aux_sym_208 (χ (μ r)))))
    have aux_sym_2634 : ∀ r, z (algebraMap B U (ι r)) = x r := fun r => (congrArg z (aux_sym_8407 r)).trans ((RingHom.congr_fun aux_sym_7014 _).trans (h0 r))
    have aux_sym_1850 : ∀ b, z.comp (algebraMap B U) b ∈ v.V := fun b => by
      letI := ι.toAlgebra
      obtain ⟨w, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (IsIntegral.map_of_comp_eq x (z.comp (algebraMap B U)) (RingHom.ext aux_sym_2634).symm
        (aux_sym_6691.to_isIntegral b))
      exact e ▸ w.2
    have e : (RingHom.codRestrict _ _ aux_sym_1850).comp ι = x := RingHom.ext fun r => Subtype.ext (aux_sym_2634 r)
    have ev : ∀ q : Q, W.aux_sym_9184 y (q.1 ⟨β, hβ⟩) (z (η q)) := fun q => ⟨p1.aux_sym_208, _, (RingHom.congr_fun aux_sym_619 q).symm⟩
    refine ⟨_, ⟨e, ⟨E, e.symm ▸ on⟩, hβ, z, fun _ => rfl, ev⟩, fun x' ⟨e', _, _, z', h', aux_sym_6025⟩ => RingHom.ext fun b => Subtype.ext
      ((h' b).symm.trans (top.ge.trans (sup_le (c := z'.eqLocus z) ?_ ?_) trivial))⟩
    · rintro _ ⟨r, rfl⟩
      exact RingHom.congr_fun (IsLocalization.ringHom_ext (.powers (p : a.R)) (j := z'.comp ρ) (k := z.comp ρ) (RingHom.ext fun r =>
        ((congrArg z' (aux_sym_8407 r)).symm.trans ((h' _).trans (congrArg _ (RingHom.congr_fun e' r)))).trans ((aux_sym_2634 r).symm.trans (congrArg z (aux_sym_8407 r))))) r
    rintro _ ⟨q, rfl⟩
    exact (aux_sym_6025 q).aux_lem_361 (ev q)
  · have p1 := aux_lem_26860 hs on
    obtain ⟨z, hz⟩ := aux_sym_4565 (p := p) U (aux_sym_5049 v x) aux_decl_220
    obtain ⟨β, h⟩ := (T.pt y p1.aux_sym_208 p1.le).2 (z.comp η) (by
      rw [RingHom.comp_assoc, ← sq]; exact aux_sym_4813 _ y E (z.comp ρ) on (RingHom.ext fun r => (congrArg z (aux_sym_8407 r)).symm.trans (hz _)))
    refine ⟨β, β.2, fun β' => ⟨fun ⟨_, b, z', h', ev⟩ => (h ⟨β', b⟩).1 ?_, fun ⟨γ, c, e⟩ =>
      ⟨⟨E, on⟩, e ▸ aux_mem_lem_1978 A t β c, z, hz, (h ⟨β', _⟩).2 ⟨γ, c, e⟩⟩⟩⟩
    rwa [IsLocalization.ringHom_ext (.powers (p : B)) (j := z) (k := z') (RingHom.ext fun r => (hz r).trans (h' r).symm)]
  rintro x y β ⟨⟨E, on⟩, hβ, z, hz, ev⟩ l
  have p1 := aux_lem_26860 hs on
  have n := A.aux_ne_zero_lem_1060 p1.aux_sym_208 p1.le
  obtain ⟨aux_sym_3336, v1⟩ := (A.val _ _ (t _ hβ).1 (W.i δ.j) l).2 y p1.aux_sym_208
  obtain ⟨⟨-, n', -⟩, v2⟩ := cf _ y E on
  rw [← hz, hg, map_mul, hz, (ev _).aux_lem_361 (T.g l ⟨β, hβ⟩ ▸ (v1 n).1 :), map_mul, MulMemClass.coe_mul, show (x (ι _) : ℂ) = _ from v2 _]
  simp; field_simp

end aux_sym_6671.aux_sym_2206.AuxNs6461
