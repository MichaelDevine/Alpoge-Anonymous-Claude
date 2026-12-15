import Proofs.ArtinGalois.SemiabelianArtinGaloisNs8

noncomputable section

namespace Arithmetic2.AbelianHeights.Semiabelian

open Function

namespace ArtinGaloisNs3038

variable {k : Type} [Field k]

lemma artin_galois_mem_lem_604 {s : Set (ArtinGaloisNs8 k)} {g : ArtinGaloisNs8 k ≃ₐ[k] ArtinGaloisNs8 k} (hg : g ∈ schemes_curves_eq_lem_1644 s) :
    g (polynomialRingsDef_42 k) = polynomialRingsDef_42 k ∧ (∀ x ∈ s, g x = x) ∧ ∀ x, IsAlgebraic k x → g x = x := by
  simp only [schemes_curves_eq_lem_1644, mem_fixingSubgroup_iff, AlgEquiv.smul_def] at hg
  exact ⟨hg _ (Or.inl (Set.mem_insert _ _)), fun x hx => hg x (Or.inl (Set.mem_insert_of_mem _ hx)),
    fun x hx => hg x (Or.inr hx)⟩

lemma artin_galois_eq_lem_8400 {u : ArtinGaloisNs8 k} {g : ArtinGaloisNs8 k ≃ₐ[k] ArtinGaloisNs8 k} (hu : g u = u)
    (a : Algebra.adjoin k {u}) : g a = a := by
  have h : Algebra.adjoin k {u} ≤
      AlgHom.equalizer (g : ArtinGaloisNs8 k →ₐ[k] ArtinGaloisNs8 k) (AlgHom.id k _) :=
    Algebra.adjoin_le (by simpa using hu)
  exact h a.2

lemma matrix_linear_mem_of_mvpoly_poly_lem {u : ArtinGaloisNs8 k} {g : ArtinGaloisNs8 k ≃ₐ[k] ArtinGaloisNs8 k} (hu : g u = u) {x : ArtinGaloisNs8 k}
    (hx : x ∈ valPrimeDef u) : g x ∈ valPrimeDef u := by
  let g' : ArtinGaloisNs8 k →ₐ[Algebra.adjoin k {u}] ArtinGaloisNs8 k :=
    { (g : ArtinGaloisNs8 k →+* ArtinGaloisNs8 k) with commutes' := fun a => artin_galois_eq_lem_8400 hu a }
  exact (show IsIntegral _ x from hx).map g'

lemma artin_galois_eq_lem_5974 {u : ArtinGaloisNs8 k} (hu : u = polynomialRingsDef_42 k ∨ u = (polynomialRingsDef_42 k)⁻¹) {g : ArtinGaloisNs8 k ≃ₐ[k] ArtinGaloisNs8 k}
    (ht : g (polynomialRingsDef_42 k) = polynomialRingsDef_42 k) : g u = u := by
  rcases hu with rfl | rfl <;> simp [ht, map_inv₀]

lemma artin_galois_prop_of_ideal_lem_26 {u : ArtinGaloisNs8 k} (P : Ideal (valPrimeDef u)) [P.IsMaximal]
    {O : ValuationSubring (ArtinGaloisNs8 k)}
    (hO : (∀ x, x ∈ O ↔ ∃ a b : valPrimeDef u, b ∉ P ∧ x * b = a) ∧
      ∀ x : valPrimeDef u, x.1 ∈ O.nonunits ↔ x ∈ P)
    {g : ArtinGaloisNs8 k ≃ₐ[k] ArtinGaloisNs8 k} (hg : ∀ x ∈ valPrimeDef u, g x ∈ valPrimeDef u)
    (h_step_hyp_13988 : ∀ x : valPrimeDef u, (⟨g x, hg x x.2⟩ : valPrimeDef u) - x ∈ P) : CoreArithmeticNs22 O g id := by
  have hunit : ∀ c : valPrimeDef u, c ∉ P → O.valuation c.1 = 1 := by
    intro c hc
    have h1 : c.1 ∈ O := (hO.1 _).mpr
      ⟨c, 1, fun h => (Ideal.IsMaximal.ne_top ‹_›) ((Ideal.eq_top_iff_one _).mpr h), mul_one _⟩
    exact le_antisymm ((O.valuation_le_one_iff _).mpr h1)
      (not_lt.mp fun h => hc ((hO.2 c).mp ((O.mem_nonunits_iff).mpr h)))
  intro x hx
  obtain ⟨a, b, hb, hxb⟩ := (hO.1 x).mp hx
  set ga : valPrimeDef u := ⟨g a, hg a a.2⟩ with hga
  set gb : valPrimeDef u := ⟨g b, hg b b.2⟩ with h_dvd_hyp
  have hgb : gb ∉ P := fun h => hb (by
    have := P.sub_mem h (h_step_hyp_13988 b); rwa [sub_sub_cancel] at this)
  have hgx : g x * gb.1 = ga.1 := by simp only [ga, gb, ← hxb, map_mul]
  refine ⟨(hO.1 _).mpr ⟨ga, gb, hgb, hgx⟩, hx, ?_⟩
  have hw : ga * b - a * gb ∈ P := by
    have : ga * b - a * gb = (ga - a) * b - a * (gb - b) := by ring
    rw [this]; exact P.sub_mem (P.mul_mem_right _ (h_step_hyp_13988 a)) (P.mul_mem_left _ (h_step_hyp_13988 b))
  have core_arithmetic_eq_lem_15176 := (O.mem_nonunits_iff).mp ((hO.2 _).mpr hw)
  have mvpoly_poly_tot_deg_le_lem_206 : (g x - id x) * (gb * b : valPrimeDef u).1 = (ga * b - a * gb : valPrimeDef u).1 := by
    show (g x - x) * (gb.1 * b.1) = ga.1 * b.1 - a.1 * gb.1
    linear_combination b.1 * hgx - gb.1 * hxb
  have h_ne_zero_hyp_1932 : gb * b ∉ P := fun h =>
    (Ideal.IsPrime.mem_or_mem (Ideal.IsMaximal.isPrime ‹_›) h).elim hgb hb
  rw [O.mem_nonunits_iff]
  rw [← mvpoly_poly_tot_deg_le_lem_206, map_mul, hunit _ h_ne_zero_hyp_1932, mul_one] at core_arithmetic_eq_lem_15176
  exact core_arithmetic_eq_lem_15176


variable {p : ℕ} {s : Set (ArtinGaloisNs8 k)}

abbrev polynomialRingsDef_528 (χ : schemes_curves_eq_lem_1644 s →* Multiplicative (ZMod p)) : IntermediateField k (ArtinGaloisNs8 k) :=
  IntermediateField.fixedField (χ.ker.map (schemes_curves_eq_lem_1644 s).subtype)

lemma artin_galois_eq_of_zmod_lem_14 {χ : schemes_curves_eq_lem_1644 s →* Multiplicative (ZMod p)} {x : ArtinGaloisNs8 k} :
    x ∈ polynomialRingsDef_528 χ ↔ ∀ n : schemes_curves_eq_lem_1644 s, χ n = 1 → n.1 x = x := by
  simp only [polynomialRingsDef_528, IntermediateField.mem_fixedField_iff, Subgroup.mem_map, MonoidHom.mem_ker]
  constructor
  · intro h n hn; exact h _ ⟨n, hn, rfl⟩
  · rintro h _ ⟨n, hn, rfl⟩; exact h n hn

lemma artin_galois_mem_of_zmod_lem {χ : schemes_curves_eq_lem_1644 s →* Multiplicative (ZMod p)} {x : ArtinGaloisNs8 k}
    (h : ∀ g : schemes_curves_eq_lem_1644 s, g.1 x = x) : x ∈ polynomialRingsDef_528 χ :=
  artin_galois_eq_of_zmod_lem_14.mpr fun n _ => h n

lemma artin_galois_eq_lem_8726 (g : schemes_curves_eq_lem_1644 s) (r : RatFunc k) :
    g.1 (algebraMap (RatFunc k) (ArtinGaloisNs8 k) r) = algebraMap (RatFunc k) (ArtinGaloisNs8 k) r := by
  let φ : Polynomial k →ₐ[k] ArtinGaloisNs8 k := (IsScalarTower.toAlgHom k (RatFunc k) (ArtinGaloisNs8 k)).comp
    (IsScalarTower.toAlgHom k (Polynomial k) (RatFunc k))
  have hφ : (g.1 : ArtinGaloisNs8 k →ₐ[k] ArtinGaloisNs8 k).comp φ = φ := by
    apply Polynomial.algHom_ext
    have := (artin_galois_mem_lem_604 g.2).1
    simpa [φ, polynomialRingsDef_42, RatFunc.algebraMap_X] using this
  have hq : ∀ q : Polynomial k, g.1 (φ q) = φ q := fun q => AlgHom.congr_fun hφ q
  rw [← RatFunc.num_div_denom r, map_div₀, map_div₀]
  simp only [φ, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom'] at hq
  rw [hq, hq]

lemma galois_prop_lem [Fact p.Prime] [CharP k p] (χ : schemes_curves_eq_lem_1644 s →* Multiplicative (ZMod p)) :
    IsGalois (polynomialRingsDef_528 χ) (ArtinGaloisNs8 k) := by
  have : CharP (ArtinGaloisNs8 k) p := charP_of_injective_algebraMap (algebraMap k (ArtinGaloisNs8 k)).injective p
  have : CharP (polynomialRingsDef_528 χ) p := charP_of_injective_algebraMap (algebraMap k (polynomialRingsDef_528 χ)).injective p
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have h_step_hyp_35818 : PerfectRing (polynomialRingsDef_528 χ) p := by
    refine PerfectRing.ofSurjective _ _ fun x => ?_
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x : ArtinGaloisNs8 k) hp
    have hyL : y ∈ polynomialRingsDef_528 χ := artin_galois_eq_of_zmod_lem_14.mpr fun n hn => by
      apply frobenius_inj (ArtinGaloisNs8 k) p
      rw [frobenius_def, frobenius_def, ← map_pow, hy]
      exact artin_galois_eq_of_zmod_lem_14.mp x.2 n hn
    exact ⟨⟨y, hyL⟩, Subtype.ext (by simpa [frobenius_def] using hy)⟩
  have : PerfectField (polynomialRingsDef_528 χ) := PerfectRing.toPerfectField _ p
  have halg : Algebra.IsAlgebraic (polynomialRingsDef_528 χ) (ArtinGaloisNs8 k) := by
    constructor
    intro x
    obtain ⟨f, core_arithmetic_eq_zero_lem_46, hf⟩ := (Algebra.IsAlgebraic.isAlgebraic x : IsAlgebraic (RatFunc k) x)
    let φ : RatFunc k →+* polynomialRingsDef_528 χ := (algebraMap (RatFunc k) (ArtinGaloisNs8 k)).codRestrict (polynomialRingsDef_528 χ)
      (fun r => artin_galois_mem_of_zmod_lem fun g => artin_galois_eq_lem_8726 g r)
    refine ⟨f.map φ, (Polynomial.map_ne_zero_iff φ.injective).mpr core_arithmetic_eq_zero_lem_46, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hf
  have : IsAlgClosure (polynomialRingsDef_528 χ) (ArtinGaloisNs8 k) := ⟨inferInstance, halg⟩
  exact isGalois_iff.mpr ⟨inferInstance, inferInstance⟩

def toG {χ : schemes_curves_eq_lem_1644 s →* Multiplicative (ZMod p)} :
    (ArtinGaloisNs8 k ≃ₐ[polynomialRingsDef_528 χ] ArtinGaloisNs8 k) →* schemes_curves_eq_lem_1644 s where
  toFun σ := ⟨σ.restrictScalars k, by
    simp only [schemes_curves_eq_lem_1644, mem_fixingSubgroup_iff, AlgEquiv.smul_def]
    intro x hx
    have hxL : x ∈ polynomialRingsDef_528 χ := artin_galois_mem_of_zmod_lem fun g => by
      rcases hx with hx | hx
      · rcases Set.mem_insert_iff.mp hx with rfl | hx
        · exact (artin_galois_mem_lem_604 g.2).1
        · exact (artin_galois_mem_lem_604 g.2).2.1 x hx
      · exact (artin_galois_mem_lem_604 g.2).2.2 x hx
    exact σ.commutes ⟨x, hxL⟩⟩
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

lemma artin_galois_eq_of_prime_zmod_lem_10 [Fact p.Prime] [CharP k p] {χ : schemes_curves_eq_lem_1644 s →* Multiplicative (ZMod p)}
    (hunr : IsDerivCoeffExistsPred χ) (σ : ArtinGaloisNs8 k ≃ₐ[polynomialRingsDef_528 χ] ArtinGaloisNs8 k) :
    ∃ n : schemes_curves_eq_lem_1644 s, χ n = 1 ∧ ∀ x, n.1 x = σ x := by
  have := galois_prop_lem χ
  obtain ⟨s', h_step_hyp_44794, hs'⟩ := hunr.1
  let N' : Subgroup (ArtinGaloisNs8 k ≃ₐ[polynomialRingsDef_528 χ] ArtinGaloisNs8 k) := (χ.comp toG).ker
  have hfin : FiniteDimensional (polynomialRingsDef_528 χ) (IntermediateField.adjoin (polynomialRingsDef_528 χ) s') := by
    have : Finite s' := h_step_hyp_44794.to_subtype
    exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have hle : (IntermediateField.adjoin (polynomialRingsDef_528 χ) s').fixingSubgroup ≤ N' := by
    intro τ hτ
    rw [IntermediateField.mem_fixingSubgroup_iff] at hτ
    simp only [N', MonoidHom.mem_ker, MonoidHom.comp_apply]
    exact hs' _ fun x hx => hτ x (IntermediateField.subset_adjoin _ _ hx)
  have hopen : IsOpen (N' : Set (ArtinGaloisNs8 k ≃ₐ[polynomialRingsDef_528 χ] ArtinGaloisNs8 k)) :=
    Subgroup.isOpen_mono hle (IntermediateField.fixingSubgroup_isOpen _)
  have hclosed : IsClosed (N' : Set (ArtinGaloisNs8 k ≃ₐ[polynomialRingsDef_528 χ] ArtinGaloisNs8 k)) :=
    Subgroup.isClosed_of_isOpen N' hopen
  have hfix : (IntermediateField.fixedField N').fixingSubgroup = N' :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨N', hclosed⟩
  have hbot : IntermediateField.fixedField N' = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [IntermediateField.mem_fixedField_iff] at hx
    have hxL : x ∈ polynomialRingsDef_528 χ := artin_galois_eq_of_zmod_lem_14.mpr fun n hn => by
      let h_step_hyp_8478 : ArtinGaloisNs8 k ≃ₐ[polynomialRingsDef_528 χ] ArtinGaloisNs8 k :=
        AlgEquiv.ofRingEquiv (f := n.1.toRingEquiv) (fun c => artin_galois_eq_of_zmod_lem_14.mp c.2 n hn)
      have e : toG h_step_hyp_8478 = n := Subtype.ext (AlgEquiv.ext fun _ => rfl)
      have : h_step_hyp_8478 ∈ N' := by
        simp only [N', MonoidHom.mem_ker, MonoidHom.comp_apply, e, hn]
      exact hx h_step_hyp_8478 this
    exact IntermediateField.mem_bot.mpr ⟨⟨x, hxL⟩, rfl⟩
  rw [hbot, IntermediateField.fixingSubgroup_bot] at hfix
  have hσ : σ ∈ N' := hfix ▸ Subgroup.mem_top σ
  exact ⟨toG σ, hσ, fun x => rfl⟩

def val_lt_lem_128 (τ : schemes_curves_eq_lem_1644 s) (z : ArtinGaloisNs8 k) (a : ZMod p) : ArtinGaloisNs8 k := (τ ^ a.val : schemes_curves_eq_lem_1644 s).1 z

lemma arithmeticAction [Fact p.Prime] {χ : schemes_curves_eq_lem_1644 s →* Multiplicative (ZMod p)} {τ : schemes_curves_eq_lem_1644 s}
    (hτ : χ τ = Multiplicative.ofAdd 1) {z : ArtinGaloisNs8 k} (hz : z ∈ polynomialRingsDef_528 χ) (g : schemes_curves_eq_lem_1644 s) :
    g.1 z = val_lt_lem_128 τ z (Multiplicative.toAdd (χ g)) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  set v := (Multiplicative.toAdd (χ g)).val
  have core_arithmetic_eq_lem_15176 : χ (τ ^ v) = χ g := by
    rw [map_pow, hτ, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]; rfl
  have hn : χ ((τ ^ v)⁻¹ * g) = 1 := by rw [map_mul, map_inv, core_arithmetic_eq_lem_15176, inv_mul_cancel]
  have h1 := artin_galois_eq_of_zmod_lem_14.mp hz _ hn
  have : g = τ ^ v * ((τ ^ v)⁻¹ * g) := by group
  conv_lhs => rw [this]
  rw [Subgroup.coe_mul, AlgEquiv.mul_apply, h1]; rfl

lemma artin_galois_eq_of_prime_zmod_lem [Fact p.Prime] {χ : schemes_curves_eq_lem_1644 s →* Multiplicative (ZMod p)} {τ : schemes_curves_eq_lem_1644 s}
    (hτ : χ τ = Multiplicative.ofAdd 1) {z : ArtinGaloisNs8 k} (hz : z ∈ polynomialRingsDef_528 χ) (g : schemes_curves_eq_lem_1644 s)
    (a : ZMod p) : g.1 (val_lt_lem_128 τ z a) = val_lt_lem_128 τ z (Multiplicative.toAdd (χ g) + a) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have := arithmeticAction hτ hz (g * τ ^ a.val)
  rw [Subgroup.coe_mul, AlgEquiv.mul_apply] at this
  rw [val_lt_lem_128, this, map_mul, map_pow, hτ, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  rfl

def coeffSumDef_6 {u : ArtinGaloisNs8 k} (hu : u = polynomialRingsDef_42 k ∨ u = (polynomialRingsDef_42 k)⁻¹) (τ : schemes_curves_eq_lem_1644 s) (a : ZMod p) :
    valPrimeDef u →+* valPrimeDef u where
  toFun x := ⟨val_lt_lem_128 τ x.1 a, matrix_linear_mem_of_mvpoly_poly_lem (artin_galois_eq_lem_5974 hu (artin_galois_mem_lem_604 (τ ^ a.val).2).1) x.2⟩
  map_one' := Subtype.ext (by simp [val_lt_lem_128])
  map_mul' x y := Subtype.ext (by simp [val_lt_lem_128])
  map_zero' := Subtype.ext (by simp [val_lt_lem_128])
  map_add' x y := Subtype.ext (by simp [val_lt_lem_128])

def core_arithmetic_eq_lem_90 (s : Set (ArtinGaloisNs8 k)) {u : ArtinGaloisNs8 k} (hu : u = polynomialRingsDef_42 k ∨ u = (polynomialRingsDef_42 k)⁻¹) :
    Subalgebra (Algebra.adjoin k {u}) (valPrimeDef u) where
  carrier := {x | ∀ g : schemes_curves_eq_lem_1644 s, g.1 x.1 = x.1}
  mul_mem' {a b} ha hb g := by simp [ha g, hb g]
  add_mem' {a b} ha hb g := by simp [ha g, hb g]
  algebraMap_mem' a g := artin_galois_eq_lem_8400 (artin_galois_eq_lem_5974 hu (artin_galois_mem_lem_604 g.2).1) a

def idealPrimeZmodDef [Fact p.Prime] {u : ArtinGaloisNs8 k} (hu : u = polynomialRingsDef_42 k ∨ u = (polynomialRingsDef_42 k)⁻¹)
    (χ : schemes_curves_eq_lem_1644 s →* Multiplicative (ZMod p))
    (τ : schemes_curves_eq_lem_1644 s) : Ideal (core_arithmetic_eq_lem_90 s hu) where
  carrier := {r | ∃ z : valPrimeDef u, z.1 ∈ polynomialRingsDef_528 χ ∧ ∑ b : ZMod p, coeffSumDef_6 hu τ b z = r.1}
  add_mem' := by
    rintro r r' ⟨z, hz, hr⟩ ⟨z', hz', hr'⟩
    refine ⟨z + z', add_mem hz hz', ?_⟩
    show _ = r.1 + r'.1
    rw [← hr, ← hr', ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => RingHom.map_add _ _ _
  zero_mem' := ⟨0, zero_mem _, by simp⟩
  smul_mem' := by
    rintro c r ⟨z, hz, hr⟩
    refine ⟨c.1 * z, mul_mem (artin_galois_mem_of_zmod_lem c.2) hz, ?_⟩
    have hc : ∀ b : ZMod p, coeffSumDef_6 hu τ b c.1 = c.1 := fun b => Subtype.ext (c.2 _)
    show _ = c.1 * r.1
    rw [← hr, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [RingHom.map_mul, hc]

lemma artin_galois_not_of_ideal_prime_lem (hconj : CombinatoricsGraphNs38) (hloc : IdealStruct4) [Fact p.Prime] [CharP k p]
    {χ : schemes_curves_eq_lem_1644 s →* Multiplicative (ZMod p)} {u : ArtinGaloisNs8 k} (hu : u = polynomialRingsDef_42 k ∨ u = (polynomialRingsDef_42 k)⁻¹)
    (hunr : IsDerivCoeffExistsPred χ) {τ : schemes_curves_eq_lem_1644 s} (hτ : χ τ = Multiplicative.ofAdd 1)
    (P : Ideal (valPrimeDef u)) [P.IsMaximal]
    (hP : ∀ z : valPrimeDef u, z.1 ∈ polynomialRingsDef_528 χ → ∑ b : ZMod p, coeffSumDef_6 hu τ b z ∈ P) : False := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨hres, O, hO⟩ := hloc k u P hu inferInstance
  have h_step_hyp_49276 : ∀ g : ArtinGaloisNs8 k ≃ₐ[k] ArtinGaloisNs8 k, g ∈ schemes_curves_eq_lem_1644 s → ∀ x ∈ valPrimeDef u,
      g x ∈ valPrimeDef u := fun g hg x hx => matrix_linear_mem_of_mvpoly_poly_lem (artin_galois_eq_lem_5974 hu (artin_galois_mem_lem_604 hg).1) hx
  have h1P : (1 : valPrimeDef u) ∉ P := fun h =>
    (Ideal.IsMaximal.ne_top ‹_›) ((Ideal.eq_top_iff_one _).mpr h)
  by_cases hA : ∃ a : ZMod p, a ≠ 0 ∧ ∀ x : valPrimeDef u, x.1 ∈ polynomialRingsDef_528 χ → coeffSumDef_6 hu τ a x - x ∈ P
  · obtain ⟨a, ha0, hA⟩ := hA
    have := galois_prop_lem (s := s) χ
    let ι : (valPrimeDef u).toSubring →+* valPrimeDef u :=
      { toFun := fun x => ⟨x.1, x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
        map_zero' := rfl, map_add' := fun _ _ => rfl }
    let _ : Field (valPrimeDef u ⧸ P) := Ideal.Quotient.field P
    let e : (valPrimeDef u).toSubring →+* valPrimeDef u ⧸ P := (Ideal.Quotient.mk P).comp ι
    let e' : (valPrimeDef u).toSubring →+* valPrimeDef u ⧸ P :=
      (Ideal.Quotient.mk P).comp ((coeffSumDef_6 hu τ a).comp ι)
    have h_step_hyp_20834 : polynomialRingsDef_42 k ∈ polynomialRingsDef_528 χ := artin_galois_mem_of_zmod_lem fun g => (artin_galois_mem_lem_604 g.2).1
    have hh : ∀ σ : ArtinGaloisNs8 k ≃ₐ[polynomialRingsDef_528 χ] ArtinGaloisNs8 k, ∀ x ∈ (valPrimeDef u).toSubring,
        σ x ∈ (valPrimeDef u).toSubring :=
      fun σ x hx => matrix_linear_mem_of_mvpoly_poly_lem (g := σ.restrictScalars k) (artin_galois_eq_lem_5974 hu (σ.commutes ⟨polynomialRingsDef_42 k, h_step_hyp_20834⟩)) hx
    obtain ⟨σ, hσ⟩ := hconj (polynomialRingsDef_528 χ) (ArtinGaloisNs8 k) (valPrimeDef u ⧸ P) (valPrimeDef u).toSubring hh e e' (by
      intro x c hxc
      have hxL : x.1 ∈ polynomialRingsDef_528 χ := by rw [hxc]; exact c.2
      refine Ideal.Quotient.eq.mpr ?_
      have := P.neg_mem (hA (ι x) hxL)
      rwa [neg_sub] at this)
    obtain ⟨n, hn1, h_norm_le_hyp_6⟩ := artin_galois_eq_of_prime_zmod_lem_10 hunr σ
    obtain ⟨ρ, hρ⟩ : ∃ ρ : schemes_curves_eq_lem_1644 s, ρ = τ ^ a.val * n⁻¹ := ⟨_, rfl⟩
    have h_mem_hyp_3278 := h_step_hyp_49276 ρ.1 ρ.2
    have h_step_hyp_1722 : ∀ x : valPrimeDef u, (⟨ρ.1 x, h_mem_hyp_3278 x x.2⟩ : valPrimeDef u) - x ∈ P := by
      intro x
      have hx' : (n⁻¹ : schemes_curves_eq_lem_1644 s).1 x.1 ∈ valPrimeDef u := h_step_hyp_49276 _ (n⁻¹).2 _ x.2
      have h1 := Ideal.Quotient.eq.mp (hσ ⟨_, hx'⟩)
      have e1 : coeffSumDef_6 hu τ a (ι ⟨_, hx'⟩) = ⟨ρ.1 x, h_mem_hyp_3278 x x.2⟩ :=
        Subtype.ext (by simp only [coeffSumDef_6, val_lt_lem_128, ι, hρ, Subgroup.coe_mul, AlgEquiv.mul_apply]; rfl)
      have e2 : ι ⟨σ ((n⁻¹ : schemes_curves_eq_lem_1644 s).1 x.1), hh σ _ hx'⟩ = x := Subtype.ext (by
        show σ _ = x.1
        rw [← h_norm_le_hyp_6, Subgroup.coe_inv, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply])
      have h2 : coeffSumDef_6 hu τ a (ι ⟨_, hx'⟩) - ι ⟨σ ((n⁻¹ : schemes_curves_eq_lem_1644 s).1 x.1), hh σ _ hx'⟩ ∈ P := h1
      rwa [e1, e2] at h2
    have hcong := artin_galois_prop_of_ideal_lem_26 P hO (g := ρ.1) h_mem_hyp_3278 h_step_hyp_1722
    have abs_le_of_det_lem_2 : ∀ c : k, algebraMap k (ArtinGaloisNs8 k) c ∈ valPrimeDef u := fun c =>
      isIntegral_algebraMap (R := Algebra.adjoin k {u})
        (x := ⟨algebraMap k _ c, (Algebra.adjoin k {u}).algebraMap_mem c⟩)
    have hc : ∀ c : k, algebraMap k (ArtinGaloisNs8 k) c ∈ O := fun c =>
      (hO.1 _).mpr ⟨⟨algebraMap k _ c, abs_le_of_det_lem_2 c⟩, 1, h1P, by simp⟩
    have h := hunr.2 ρ O hc hcong
    apply ha0
    rw [hρ, map_mul, map_inv, hn1, inv_one, mul_one, map_pow, hτ, ← ofAdd_nsmul, nsmul_eq_mul,
      mul_one, ZMod.natCast_zmod_val] at h
    simpa using h
  · have hB : ∀ a : ZMod p, ∃ x : valPrimeDef u, x.1 ∈ polynomialRingsDef_528 χ ∧ (a ≠ 0 → coeffSumDef_6 hu τ a x - x ∉ P) := by
      intro a
      by_cases ha : a = 0
      · exact ⟨1, one_mem _, fun h => (h ha).elim⟩
      · by_contra coeff_ne_zero_of_val_lem
        exact hA ⟨a, ha, fun x hx => by by_contra h; exact coeff_ne_zero_of_val_lem ⟨x, hx, fun _ => h⟩⟩
    choose x hxL hxP using hB
    choose c h_step_hyp_51144 h_step_hyp_54798 using fun a => hres (coeffSumDef_6 hu τ a (x a))
    obtain ⟨z, hz⟩ : ∃ z : valPrimeDef u, z = ∏ a ∈ Finset.univ.erase (0 : ZMod p), (x a - c a) :=
      ⟨_, rfl⟩
    have h_step_hyp_2236 : ∀ a b : ZMod p, coeffSumDef_6 hu τ b (c a) = c a := fun a b =>
      Subtype.ext ((artin_galois_mem_lem_604 (τ ^ b.val).2).2.2 _ (h_step_hyp_51144 a))
    have prop_fld_2202 : ∀ a, (c a).1 ∈ polynomialRingsDef_528 χ := fun a => artin_galois_mem_of_zmod_lem fun g => (artin_galois_mem_lem_604 g.2).2.2 _ (h_step_hyp_51144 a)
    have h_mem_hyp_3538 : z.1 ∈ polynomialRingsDef_528 χ := by
      have matrix_linear_eq_lem_13028 : z.1 = ∏ a ∈ Finset.univ.erase (0 : ZMod p), ((x a).1 - (c a).1) := by
        rw [hz]; exact map_prod (valPrimeDef u).val (fun a => x a - c a) _
      rw [matrix_linear_eq_lem_13028]
      exact prod_mem fun a _ => sub_mem (hxL a) (prop_fld_2202 a)
    have hsum := hP z h_mem_hyp_3538
    have h_abs_hyp_36 : ∀ b ∈ Finset.univ.erase (0 : ZMod p), coeffSumDef_6 hu τ b z ∈ P := by
      intro b hb
      have ht : coeffSumDef_6 hu τ b z = ∏ a ∈ Finset.univ.erase (0 : ZMod p), (coeffSumDef_6 hu τ b (x a) - c a) := by
        rw [hz]
        exact (map_prod (coeffSumDef_6 hu τ b).toMonoidHom _ _).trans
          (Finset.prod_congr rfl fun a _ => by
            show coeffSumDef_6 hu τ b (x a - c a) = _
            rw [RingHom.map_sub, h_step_hyp_2236])
      rw [ht, ← Finset.mul_prod_erase _ _ hb]
      exact P.mul_mem_right _ (h_step_hyp_54798 b)
    have h0 : coeffSumDef_6 hu τ 0 z = z := Subtype.ext (by
      show (τ ^ (0 : ZMod p).val : schemes_curves_eq_lem_1644 s).1 z.1 = z.1
      rw [ZMod.val_zero, pow_zero]; rfl)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), h0] at hsum
    have h_step_hyp_8818 : z ∈ P := by
      have := P.sub_mem hsum (Ideal.sum_mem _ h_abs_hyp_36)
      rwa [add_sub_cancel_right] at this
    rw [hz] at h_step_hyp_8818
    obtain ⟨a, ha, h_supp_mem_hyp_66⟩ := Ideal.IsPrime.prod_mem_iff.mp h_step_hyp_8818
    apply hxP a (Finset.ne_of_mem_erase ha)
    have := P.sub_mem (h_step_hyp_54798 a) h_supp_mem_hyp_66
    rwa [sub_sub_sub_cancel_right] at this

lemma separable_sum_mem_of_ncard_lem (hconj : CombinatoricsGraphNs38) (hloc : IdealStruct4) [Fact p.Prime] [CharP k p]
    {χ : schemes_curves_eq_lem_1644 s →* Multiplicative (ZMod p)} {u : ArtinGaloisNs8 k} (hu : u = polynomialRingsDef_42 k ∨ u = (polynomialRingsDef_42 k)⁻¹)
    (hunr : IsDerivCoeffExistsPred χ) {τ : schemes_curves_eq_lem_1644 s} (hτ : χ τ = Multiplicative.ofAdd 1) :
    ∃ z ∈ valPrimeDef u, z ∈ polynomialRingsDef_528 χ ∧ ∑ a : ZMod p, val_lt_lem_128 τ z a = 1 := by
  by_contra coeff_ne_zero_of_val_lem
  have h1 : (1 : core_arithmetic_eq_lem_90 s hu) ∉ idealPrimeZmodDef hu χ τ := by
    intro h
    obtain ⟨z, hz, h⟩ : ∃ z : valPrimeDef u, z.1 ∈ polynomialRingsDef_528 χ ∧
        ∑ b : ZMod p, coeffSumDef_6 hu τ b z = (1 : core_arithmetic_eq_lem_90 s hu).1 := h
    refine coeff_ne_zero_of_val_lem ⟨z.1, z.2, hz, ?_⟩
    have := congrArg Subtype.val h
    simpa [coeffSumDef_6] using this
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal _ ((Ideal.ne_top_iff_one _).mpr h1)
  have : Algebra.IsIntegral (core_arithmetic_eq_lem_90 s hu) (valPrimeDef u) := by
    constructor; intro x
    obtain ⟨f, hf, hfx⟩ := Algebra.IsIntegral.isIntegral (R := Algebra.adjoin k {u}) x
    refine ⟨f.map (algebraMap (Algebra.adjoin k {u}) (core_arithmetic_eq_lem_90 s hu)), hf.map _, ?_⟩
    rw [Polynomial.eval₂_map]; exact hfx
  obtain ⟨P, hP, h_step_hyp_1450⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral m
    (fun r hr => by
      have : (r : valPrimeDef u) = 0 := hr
      rw [show r = 0 from Subtype.ext this]; exact zero_mem _)
  refine artin_galois_not_of_ideal_prime_lem hconj hloc hu hunr hτ P fun z hz => ?_
  have hr : ∀ g : schemes_curves_eq_lem_1644 s,
      g.1 (∑ b : ZMod p, coeffSumDef_6 hu τ b z).1 = (∑ b : ZMod p, coeffSumDef_6 hu τ b z).1 := by
    intro g
    have hs : (∑ b : ZMod p, coeffSumDef_6 hu τ b z).1 = ∑ b : ZMod p, val_lt_lem_128 τ z.1 b := by
      rw [AddSubmonoidClass.coe_finsetSum]; rfl
    rw [hs, map_sum]
    simp only [artin_galois_eq_of_prime_zmod_lem hτ hz]
    exact Fintype.sum_equiv (Equiv.addLeft _) _ _ (fun _ => rfl)
  have hmem : (⟨∑ b : ZMod p, coeffSumDef_6 hu τ b z, hr⟩ : core_arithmetic_eq_lem_90 s hu) ∈ idealPrimeZmodDef hu χ τ := ⟨z, hz, rfl⟩
  have := hIm hmem
  rw [← h_step_hyp_1450] at this
  exact this

lemma ideal_exists_of_prime_lem (hconj : CombinatoricsGraphNs38) (hloc : IdealStruct4) [Fact p.Prime] [CharP k p]
    {χ : schemes_curves_eq_lem_1644 s →* Multiplicative (ZMod p)} {u : ArtinGaloisNs8 k} (hu : u = polynomialRingsDef_42 k ∨ u = (polynomialRingsDef_42 k)⁻¹)
    (hunr : IsDerivCoeffExistsPred χ) :
    ∃ y ∈ valPrimeDef u, ∀ σ : schemes_curves_eq_lem_1644 s, σ.1 y - y = ((χ σ).toAdd.val : ℕ) := by
  have : CharP (ArtinGaloisNs8 k) p := charP_of_injective_algebraMap (algebraMap k (ArtinGaloisNs8 k)).injective p
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  by_cases matrixLinearDef_1304 : ∀ g, χ g = 1
  · exact ⟨0, zero_mem _, fun σ => by simp [matrixLinearDef_1304 σ]⟩
  simp only [not_forall] at matrixLinearDef_1304
  obtain ⟨matrixLinearDef_936, hg0⟩ := matrixLinearDef_1304
  have ha : Multiplicative.toAdd (χ matrixLinearDef_936) ≠ 0 := fun h =>
    hg0 (by simpa using congrArg Multiplicative.ofAdd h)
  obtain ⟨τ, hτ⟩ : ∃ τ, χ τ = Multiplicative.ofAdd 1 := by
    refine ⟨matrixLinearDef_936 ^ (Multiplicative.toAdd (χ matrixLinearDef_936))⁻¹.val, ?_⟩
    rw [map_pow]
    change Multiplicative.ofAdd
      ((Multiplicative.toAdd (χ matrixLinearDef_936))⁻¹.val • Multiplicative.toAdd (χ matrixLinearDef_936)) = _
    rw [nsmul_eq_mul, ZMod.natCast_zmod_val, inv_mul_cancel₀ ha]
  obtain ⟨z, h_step_hyp_3496, h_mem_hyp_3538, hT⟩ := separable_sum_mem_of_ncard_lem hconj hloc hu hunr hτ
  let c : ZMod p →+* ArtinGaloisNs8 k := ZMod.castHom dvd_rfl (ArtinGaloisNs8 k)
  refine ⟨-∑ a : ZMod p, c a * val_lt_lem_128 τ z a, ?_, fun σ => ?_⟩
  · refine neg_mem (Subalgebra.sum_mem _ fun a _ => Subalgebra.mul_mem _ ?_ ?_)
    · rw [ZMod.castHom_apply, ← ZMod.natCast_val]; exact Subalgebra.natCast_mem _ _
    · exact matrix_linear_mem_of_mvpoly_poly_lem (artin_galois_eq_lem_5974 hu (artin_galois_mem_lem_604 (τ ^ a.val).2).1) h_step_hyp_3496
  · set j := Multiplicative.toAdd (χ σ)
    rw [map_neg, map_sum]
    simp only [map_mul, artin_galois_eq_of_prime_zmod_lem hτ h_mem_hyp_3538]
    have hc : ∀ a, σ.1 (c a) = c a := fun a => by
      rw [ZMod.castHom_apply, ← ZMod.natCast_val, map_natCast]
    simp only [hc]
    have core_arithmetic_eq_of_has_deriv_lem_2 : ∑ a : ZMod p, c a * val_lt_lem_128 τ z (j + a) = ∑ b : ZMod p, c (b - j) * val_lt_lem_128 τ z b :=
      Fintype.sum_equiv (Equiv.addLeft j) _ _ (fun a => by simp)
    rw [core_arithmetic_eq_of_has_deriv_lem_2, ZMod.natCast_val]
    simp only [map_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hT]
    change _ = c j
    ring

end ArtinGaloisNs3038

theorem ArtinGaloisNs3038 : IsArtinGaloisEqPred432 := by
  intro hconj hloc k _ p _ _ s χ u hu hunr
  exact ArtinGaloisNs3038.ideal_exists_of_prime_lem hconj hloc hu hunr

end Arithmetic2.AbelianHeights.Semiabelian
