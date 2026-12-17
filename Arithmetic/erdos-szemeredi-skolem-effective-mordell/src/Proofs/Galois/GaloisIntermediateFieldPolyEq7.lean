import Proofs.Galois.GaloisIntermediateFieldSubmodule2

noncomputable section

namespace aux_sym_5167.aux_sym_6953.aux_sym_8254

open Function

namespace AuxNs6606

variable {k : Type} [Field k]

lemma aux_sym_5096 {s : Set (AuxNs101 k)} {g : AuxNs101 k ≃ₐ[k] AuxNs101 k} (hg : g ∈ aux_sym_4581 s) :
    g (aux_sym_353 k) = aux_sym_353 k ∧ (∀ x ∈ s, g x = x) ∧ ∀ x, IsAlgebraic k x → g x = x := by
  simp only [aux_sym_4581, mem_fixingSubgroup_iff, AlgEquiv.smul_def] at hg
  exact ⟨hg _ (Or.inl (Set.mem_insert _ _)), fun x hx => hg x (Or.inl (Set.mem_insert_of_mem _ hx)),
    fun x hx => hg x (Or.inr hx)⟩

lemma eq_of_alg_hom_lem_241 {u : AuxNs101 k} {g : AuxNs101 k ≃ₐ[k] AuxNs101 k} (hu : g u = u)
    (a : Algebra.adjoin k {u}) : g a = a := by
  have h : Algebra.adjoin k {u} ≤
      AlgHom.equalizer (g : AuxNs101 k →ₐ[k] AuxNs101 k) (AlgHom.id k _) :=
    Algebra.adjoin_le (by simpa using hu)
  exact h a.2

lemma aux_mem_lem_23 {u : AuxNs101 k} {g : AuxNs101 k ≃ₐ[k] AuxNs101 k} (hu : g u = u) {x : AuxNs101 k}
    (hx : x ∈ aux_decl_438 u) : g x ∈ aux_decl_438 u := by
  let g' : AuxNs101 k →ₐ[Algebra.adjoin k {u}] AuxNs101 k :=
    { (g : AuxNs101 k →+* AuxNs101 k) with commutes' := fun a => eq_of_alg_hom_lem_241 hu a }
  exact (show IsIntegral _ x from hx).map g'

lemma eq_of_alg_hom_lem_173 {u : AuxNs101 k} (hu : u = aux_sym_353 k ∨ u = (aux_sym_353 k)⁻¹) {g : AuxNs101 k ≃ₐ[k] AuxNs101 k}
    (ht : g (aux_sym_353 k) = aux_sym_353 k) : g u = u := by
  rcases hu with rfl | rfl <;> simp [ht, map_inv₀]

lemma of_ideal_alg_hom_lem_5 {u : AuxNs101 k} (P : Ideal (aux_decl_438 u)) [P.IsMaximal]
    {O : ValuationSubring (AuxNs101 k)}
    (hO : (∀ x, x ∈ O ↔ ∃ a b : aux_decl_438 u, b ∉ P ∧ x * b = a) ∧
      ∀ x : aux_decl_438 u, x.1 ∈ O.nonunits ↔ x ∈ P)
    {g : AuxNs101 k ≃ₐ[k] AuxNs101 k} (hg : ∀ x ∈ aux_decl_438 u, g x ∈ aux_decl_438 u)
    (h_step_12339 : ∀ x : aux_decl_438 u, (⟨g x, hg x x.2⟩ : aux_decl_438 u) - x ∈ P) : AuxNs56 O g id := by
  have hunit : ∀ c : aux_decl_438 u, c ∉ P → O.valuation c.1 = 1 := by
    intro c hc
    have h1 : c.1 ∈ O := (hO.1 _).mpr
      ⟨c, 1, fun h => (Ideal.IsMaximal.ne_top ‹_›) ((Ideal.eq_top_iff_one _).mpr h), mul_one _⟩
    exact le_antisymm ((O.valuation_le_one_iff _).mpr h1)
      (not_lt.mp fun h => hc ((hO.2 c).mp ((O.mem_nonunits_iff).mpr h)))
  intro x hx
  obtain ⟨a, b, hb, hxb⟩ := (hO.1 x).mp hx
  set ga : aux_decl_438 u := ⟨g a, hg a a.2⟩ with hga
  set gb : aux_decl_438 u := ⟨g b, hg b b.2⟩ with h_step_502
  have hgb : gb ∉ P := fun h => hb (by
    have := P.sub_mem h (h_step_12339 b); rwa [sub_sub_cancel] at this)
  have hgx : g x * gb.1 = ga.1 := by simp only [ga, gb, ← hxb, map_mul]
  refine ⟨(hO.1 _).mpr ⟨ga, gb, hgb, hgx⟩, hx, ?_⟩
  have hw : ga * b - a * gb ∈ P := by
    have : ga * b - a * gb = (ga - a) * b - a * (gb - b) := by ring
    rw [this]; exact P.sub_mem (P.mul_mem_right _ (h_step_12339 a)) (P.mul_mem_left _ (h_step_12339 b))
  have aux_sym_6589 := (O.mem_nonunits_iff).mp ((hO.2 _).mpr hw)
  have aux_sym_8200 : (g x - id x) * (gb * b : aux_decl_438 u).1 = (ga * b - a * gb : aux_decl_438 u).1 := by
    show (g x - x) * (gb.1 * b.1) = ga.1 * b.1 - a.1 * gb.1
    linear_combination b.1 * hgx - gb.1 * hxb
  have h_step_51704 : gb * b ∉ P := fun h =>
    (Ideal.IsPrime.mem_or_mem (Ideal.IsMaximal.isPrime ‹_›) h).elim hgb hb
  rw [O.mem_nonunits_iff]
  rw [← aux_sym_8200, map_mul, hunit _ h_step_51704, mul_one] at aux_sym_6589
  exact aux_sym_6589


variable {p : ℕ} {s : Set (AuxNs101 k)}

abbrev aux_sym_4696 (χ : aux_sym_4581 s →* Multiplicative (ZMod p)) : IntermediateField k (AuxNs101 k) :=
  IntermediateField.fixedField (χ.ker.map (aux_sym_4581 s).subtype)

lemma aux_lem_11780 {χ : aux_sym_4581 s →* Multiplicative (ZMod p)} {x : AuxNs101 k} :
    x ∈ aux_sym_4696 χ ↔ ∀ n : aux_sym_4581 s, χ n = 1 → n.1 x = x := by
  simp only [aux_sym_4696, IntermediateField.mem_fixedField_iff, Subgroup.mem_map, MonoidHom.mem_ker]
  constructor
  · intro h n hn; exact h _ ⟨n, hn, rfl⟩
  · rintro h _ ⟨n, hn, rfl⟩; exact h n hn

lemma mem_of_zmod_lem {χ : aux_sym_4581 s →* Multiplicative (ZMod p)} {x : AuxNs101 k}
    (h : ∀ g : aux_sym_4581 s, g.1 x = x) : x ∈ aux_sym_4696 χ :=
  aux_lem_11780.mpr fun n _ => h n

lemma alg_hom_eq_lem_335 (g : aux_sym_4581 s) (r : RatFunc k) :
    g.1 (algebraMap (RatFunc k) (AuxNs101 k) r) = algebraMap (RatFunc k) (AuxNs101 k) r := by
  let φ : Polynomial k →ₐ[k] AuxNs101 k := (IsScalarTower.toAlgHom k (RatFunc k) (AuxNs101 k)).comp
    (IsScalarTower.toAlgHom k (Polynomial k) (RatFunc k))
  have hφ : (g.1 : AuxNs101 k →ₐ[k] AuxNs101 k).comp φ = φ := by
    apply Polynomial.algHom_ext
    have := (aux_sym_5096 g.2).1
    simpa [φ, aux_sym_353, RatFunc.algebraMap_X] using this
  have hq : ∀ q : Polynomial k, g.1 (φ q) = φ q := fun q => AlgHom.congr_fun hφ q
  rw [← RatFunc.num_div_denom r, map_div₀, map_div₀]
  simp only [φ, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom'] at hq
  rw [hq, hq]

lemma galois_lem [Fact p.Prime] [CharP k p] (χ : aux_sym_4581 s →* Multiplicative (ZMod p)) :
    IsGalois (aux_sym_4696 χ) (AuxNs101 k) := by
  have : CharP (AuxNs101 k) p := charP_of_injective_algebraMap (algebraMap k (AuxNs101 k)).injective p
  have : CharP (aux_sym_4696 χ) p := charP_of_injective_algebraMap (algebraMap k (aux_sym_4696 χ)).injective p
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have h_step_31583 : PerfectRing (aux_sym_4696 χ) p := by
    refine PerfectRing.ofSurjective _ _ fun x => ?_
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x : AuxNs101 k) hp
    have hyL : y ∈ aux_sym_4696 χ := aux_lem_11780.mpr fun n hn => by
      apply frobenius_inj (AuxNs101 k) p
      rw [frobenius_def, frobenius_def, ← map_pow, hy]
      exact aux_lem_11780.mp x.2 n hn
    exact ⟨⟨y, hyL⟩, Subtype.ext (by simpa [frobenius_def] using hy)⟩
  have : PerfectField (aux_sym_4696 χ) := PerfectRing.toPerfectField _ p
  have halg : Algebra.IsAlgebraic (aux_sym_4696 χ) (AuxNs101 k) := by
    constructor
    intro x
    obtain ⟨f, aux_sym_706, hf⟩ := (Algebra.IsAlgebraic.isAlgebraic x : IsAlgebraic (RatFunc k) x)
    let φ : RatFunc k →+* aux_sym_4696 χ := (algebraMap (RatFunc k) (AuxNs101 k)).codRestrict (aux_sym_4696 χ)
      (fun r => mem_of_zmod_lem fun g => alg_hom_eq_lem_335 g r)
    refine ⟨f.map φ, (Polynomial.map_ne_zero_iff φ.injective).mpr aux_sym_706, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hf
  have : IsAlgClosure (aux_sym_4696 χ) (AuxNs101 k) := ⟨inferInstance, halg⟩
  exact isGalois_iff.mpr ⟨inferInstance, inferInstance⟩

def toG {χ : aux_sym_4581 s →* Multiplicative (ZMod p)} :
    (AuxNs101 k ≃ₐ[aux_sym_4696 χ] AuxNs101 k) →* aux_sym_4581 s where
  toFun σ := ⟨σ.restrictScalars k, by
    simp only [aux_sym_4581, mem_fixingSubgroup_iff, AlgEquiv.smul_def]
    intro x hx
    have hxL : x ∈ aux_sym_4696 χ := mem_of_zmod_lem fun g => by
      rcases hx with hx | hx
      · rcases Set.mem_insert_iff.mp hx with rfl | hx
        · exact (aux_sym_5096 g.2).1
        · exact (aux_sym_5096 g.2).2.1 x hx
      · exact (aux_sym_5096 g.2).2.2 x hx
    exact σ.commutes ⟨x, hxL⟩⟩
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

lemma eq_of_alg_hom_zmod_lem_2 [Fact p.Prime] [CharP k p] {χ : aux_sym_4581 s →* Multiplicative (ZMod p)}
    (hunr : auxDef_173 χ) (σ : AuxNs101 k ≃ₐ[aux_sym_4696 χ] AuxNs101 k) :
    ∃ n : aux_sym_4581 s, χ n = 1 ∧ ∀ x, n.1 x = σ x := by
  have := galois_lem χ
  obtain ⟨s', h_step_39542, hs'⟩ := hunr.1
  let N' : Subgroup (AuxNs101 k ≃ₐ[aux_sym_4696 χ] AuxNs101 k) := (χ.comp toG).ker
  have hfin : FiniteDimensional (aux_sym_4696 χ) (IntermediateField.adjoin (aux_sym_4696 χ) s') := by
    have : Finite s' := h_step_39542.to_subtype
    exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have hle : (IntermediateField.adjoin (aux_sym_4696 χ) s').fixingSubgroup ≤ N' := by
    intro τ hτ
    rw [IntermediateField.mem_fixingSubgroup_iff] at hτ
    simp only [N', MonoidHom.mem_ker, MonoidHom.comp_apply]
    exact hs' _ fun x hx => hτ x (IntermediateField.subset_adjoin _ _ hx)
  have hopen : IsOpen (N' : Set (AuxNs101 k ≃ₐ[aux_sym_4696 χ] AuxNs101 k)) :=
    Subgroup.isOpen_mono hle (IntermediateField.fixingSubgroup_isOpen _)
  have hclosed : IsClosed (N' : Set (AuxNs101 k ≃ₐ[aux_sym_4696 χ] AuxNs101 k)) :=
    Subgroup.isClosed_of_isOpen N' hopen
  have hfix : (IntermediateField.fixedField N').fixingSubgroup = N' :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨N', hclosed⟩
  have hbot : IntermediateField.fixedField N' = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [IntermediateField.mem_fixedField_iff] at hx
    have hxL : x ∈ aux_sym_4696 χ := aux_lem_11780.mpr fun n hn => by
      let h_step_7467 : AuxNs101 k ≃ₐ[aux_sym_4696 χ] AuxNs101 k :=
        AlgEquiv.ofRingEquiv (f := n.1.toRingEquiv) (fun c => aux_lem_11780.mp c.2 n hn)
      have e : toG h_step_7467 = n := Subtype.ext (AlgEquiv.ext fun _ => rfl)
      have : h_step_7467 ∈ N' := by
        simp only [N', MonoidHom.mem_ker, MonoidHom.comp_apply, e, hn]
      exact hx h_step_7467 this
    exact IntermediateField.mem_bot.mpr ⟨⟨x, hxL⟩, rfl⟩
  rw [hbot, IntermediateField.fixingSubgroup_bot] at hfix
  have hσ : σ ∈ N' := hfix ▸ Subgroup.mem_top σ
  exact ⟨toG σ, hσ, fun x => rfl⟩

def aux_sym_4629 (τ : aux_sym_4581 s) (z : AuxNs101 k) (a : ZMod p) : AuxNs101 k := (τ ^ a.val : aux_sym_4581 s).1 z

lemma aux_sym_47 [Fact p.Prime] {χ : aux_sym_4581 s →* Multiplicative (ZMod p)} {τ : aux_sym_4581 s}
    (hτ : χ τ = Multiplicative.ofAdd 1) {z : AuxNs101 k} (hz : z ∈ aux_sym_4696 χ) (g : aux_sym_4581 s) :
    g.1 z = aux_sym_4629 τ z (Multiplicative.toAdd (χ g)) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  set v := (Multiplicative.toAdd (χ g)).val
  have aux_sym_6589 : χ (τ ^ v) = χ g := by
    rw [map_pow, hτ, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]; rfl
  have hn : χ ((τ ^ v)⁻¹ * g) = 1 := by rw [map_mul, map_inv, aux_sym_6589, inv_mul_cancel]
  have h1 := aux_lem_11780.mp hz _ hn
  have : g = τ ^ v * ((τ ^ v)⁻¹ * g) := by group
  conv_lhs => rw [this]
  rw [Subgroup.coe_mul, AlgEquiv.mul_apply, h1]; rfl

lemma eq_of_zmod_prime_lem_2 [Fact p.Prime] {χ : aux_sym_4581 s →* Multiplicative (ZMod p)} {τ : aux_sym_4581 s}
    (hτ : χ τ = Multiplicative.ofAdd 1) {z : AuxNs101 k} (hz : z ∈ aux_sym_4696 χ) (g : aux_sym_4581 s)
    (a : ZMod p) : g.1 (aux_sym_4629 τ z a) = aux_sym_4629 τ z (Multiplicative.toAdd (χ g) + a) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have := aux_sym_47 hτ hz (g * τ ^ a.val)
  rw [Subgroup.coe_mul, AlgEquiv.mul_apply] at this
  rw [aux_sym_4629, this, map_mul, map_pow, hτ, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  rfl

def aux_sym_569 {u : AuxNs101 k} (hu : u = aux_sym_353 k ∨ u = (aux_sym_353 k)⁻¹) (τ : aux_sym_4581 s) (a : ZMod p) :
    aux_decl_438 u →+* aux_decl_438 u where
  toFun x := ⟨aux_sym_4629 τ x.1 a, aux_mem_lem_23 (eq_of_alg_hom_lem_173 hu (aux_sym_5096 (τ ^ a.val).2).1) x.2⟩
  map_one' := Subtype.ext (by simp [aux_sym_4629])
  map_mul' x y := Subtype.ext (by simp [aux_sym_4629])
  map_zero' := Subtype.ext (by simp [aux_sym_4629])
  map_add' x y := Subtype.ext (by simp [aux_sym_4629])

def aux_decl_130 (s : Set (AuxNs101 k)) {u : AuxNs101 k} (hu : u = aux_sym_353 k ∨ u = (aux_sym_353 k)⁻¹) :
    Subalgebra (Algebra.adjoin k {u}) (aux_decl_438 u) where
  carrier := {x | ∀ g : aux_sym_4581 s, g.1 x.1 = x.1}
  mul_mem' {a b} ha hb g := by simp [ha g, hb g]
  add_mem' {a b} ha hb g := by simp [ha g, hb g]
  algebraMap_mem' a g := eq_of_alg_hom_lem_241 (eq_of_alg_hom_lem_173 hu (aux_sym_5096 g.2).1) a

def idealRingHomZmodDef_3 [Fact p.Prime] {u : AuxNs101 k} (hu : u = aux_sym_353 k ∨ u = (aux_sym_353 k)⁻¹)
    (χ : aux_sym_4581 s →* Multiplicative (ZMod p))
    (τ : aux_sym_4581 s) : Ideal (aux_decl_130 s hu) where
  carrier := {r | ∃ z : aux_decl_438 u, z.1 ∈ aux_sym_4696 χ ∧ ∑ b : ZMod p, aux_sym_569 hu τ b z = r.1}
  add_mem' := by
    rintro r r' ⟨z, hz, hr⟩ ⟨z', hz', hr'⟩
    refine ⟨z + z', add_mem hz hz', ?_⟩
    show _ = r.1 + r'.1
    rw [← hr, ← hr', ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => RingHom.map_add _ _ _
  zero_mem' := ⟨0, zero_mem _, by simp⟩
  smul_mem' := by
    rintro c r ⟨z, hz, hr⟩
    refine ⟨c.1 * z, mul_mem (mem_of_zmod_lem c.2) hz, ?_⟩
    have hc : ∀ b : ZMod p, aux_sym_569 hu τ b c.1 = c.1 := fun b => Subtype.ext (c.2 _)
    show _ = c.1 * r.1
    rw [← hr, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [RingHom.map_mul, hc]

lemma of_ideal_zmod_lem (hconj : AuxNs446) (hloc : idealDef_4) [Fact p.Prime] [CharP k p]
    {χ : aux_sym_4581 s →* Multiplicative (ZMod p)} {u : AuxNs101 k} (hu : u = aux_sym_353 k ∨ u = (aux_sym_353 k)⁻¹)
    (hunr : auxDef_173 χ) {τ : aux_sym_4581 s} (hτ : χ τ = Multiplicative.ofAdd 1)
    (P : Ideal (aux_decl_438 u)) [P.IsMaximal]
    (hP : ∀ z : aux_decl_438 u, z.1 ∈ aux_sym_4696 χ → ∑ b : ZMod p, aux_sym_569 hu τ b z ∈ P) : False := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨hres, O, hO⟩ := hloc k u P hu inferInstance
  have h_step_43600 : ∀ g : AuxNs101 k ≃ₐ[k] AuxNs101 k, g ∈ aux_sym_4581 s → ∀ x ∈ aux_decl_438 u,
      g x ∈ aux_decl_438 u := fun g hg x hx => aux_mem_lem_23 (eq_of_alg_hom_lem_173 hu (aux_sym_5096 hg).1) hx
  have h1P : (1 : aux_decl_438 u) ∉ P := fun h =>
    (Ideal.IsMaximal.ne_top ‹_›) ((Ideal.eq_top_iff_one _).mpr h)
  by_cases hA : ∃ a : ZMod p, a ≠ 0 ∧ ∀ x : aux_decl_438 u, x.1 ∈ aux_sym_4696 χ → aux_sym_569 hu τ a x - x ∈ P
  · obtain ⟨a, ha0, hA⟩ := hA
    have := galois_lem (s := s) χ
    let ι : (aux_decl_438 u).toSubring →+* aux_decl_438 u :=
      { toFun := fun x => ⟨x.1, x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
        map_zero' := rfl, map_add' := fun _ _ => rfl }
    let _ : Field (aux_decl_438 u ⧸ P) := Ideal.Quotient.field P
    let e : (aux_decl_438 u).toSubring →+* aux_decl_438 u ⧸ P := (Ideal.Quotient.mk P).comp ι
    let e' : (aux_decl_438 u).toSubring →+* aux_decl_438 u ⧸ P :=
      (Ideal.Quotient.mk P).comp ((aux_sym_569 hu τ a).comp ι)
    have h_step_18435 : aux_sym_353 k ∈ aux_sym_4696 χ := mem_of_zmod_lem fun g => (aux_sym_5096 g.2).1
    have hh : ∀ σ : AuxNs101 k ≃ₐ[aux_sym_4696 χ] AuxNs101 k, ∀ x ∈ (aux_decl_438 u).toSubring,
        σ x ∈ (aux_decl_438 u).toSubring :=
      fun σ x hx => aux_mem_lem_23 (g := σ.restrictScalars k) (eq_of_alg_hom_lem_173 hu (σ.commutes ⟨aux_sym_353 k, h_step_18435⟩)) hx
    obtain ⟨σ, hσ⟩ := hconj (aux_sym_4696 χ) (AuxNs101 k) (aux_decl_438 u ⧸ P) (aux_decl_438 u).toSubring hh e e' (by
      intro x c hxc
      have hxL : x.1 ∈ aux_sym_4696 χ := by rw [hxc]; exact c.2
      refine Ideal.Quotient.eq.mpr ?_
      have := P.neg_mem (hA (ι x) hxL)
      rwa [neg_sub] at this)
    obtain ⟨n, hn1, h_step_3186⟩ := eq_of_alg_hom_zmod_lem_2 hunr σ
    obtain ⟨ρ, hρ⟩ : ∃ ρ : aux_sym_4581 s, ρ = τ ^ a.val * n⁻¹ := ⟨_, rfl⟩
    have h_step_42511 := h_step_43600 ρ.1 ρ.2
    have h_step_1489 : ∀ x : aux_decl_438 u, (⟨ρ.1 x, h_step_42511 x x.2⟩ : aux_decl_438 u) - x ∈ P := by
      intro x
      have hx' : (n⁻¹ : aux_sym_4581 s).1 x.1 ∈ aux_decl_438 u := h_step_43600 _ (n⁻¹).2 _ x.2
      have h1 := Ideal.Quotient.eq.mp (hσ ⟨_, hx'⟩)
      have e1 : aux_sym_569 hu τ a (ι ⟨_, hx'⟩) = ⟨ρ.1 x, h_step_42511 x x.2⟩ :=
        Subtype.ext (by simp only [aux_sym_569, aux_sym_4629, ι, hρ, Subgroup.coe_mul, AlgEquiv.mul_apply]; rfl)
      have e2 : ι ⟨σ ((n⁻¹ : aux_sym_4581 s).1 x.1), hh σ _ hx'⟩ = x := Subtype.ext (by
        show σ _ = x.1
        rw [← h_step_3186, Subgroup.coe_inv, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply])
      have h2 : aux_sym_569 hu τ a (ι ⟨_, hx'⟩) - ι ⟨σ ((n⁻¹ : aux_sym_4581 s).1 x.1), hh σ _ hx'⟩ ∈ P := h1
      rwa [e1, e2] at h2
    have hcong := of_ideal_alg_hom_lem_5 P hO (g := ρ.1) h_step_42511 h_step_1489
    have aux_sym_9896 : ∀ c : k, algebraMap k (AuxNs101 k) c ∈ aux_decl_438 u := fun c =>
      isIntegral_algebraMap (R := Algebra.adjoin k {u})
        (x := ⟨algebraMap k _ c, (Algebra.adjoin k {u}).algebraMap_mem c⟩)
    have hc : ∀ c : k, algebraMap k (AuxNs101 k) c ∈ O := fun c =>
      (hO.1 _).mpr ⟨⟨algebraMap k _ c, aux_sym_9896 c⟩, 1, h1P, by simp⟩
    have h := hunr.2 ρ O hc hcong
    apply ha0
    rw [hρ, map_mul, map_inv, hn1, inv_one, mul_one, map_pow, hτ, ← ofAdd_nsmul, nsmul_eq_mul,
      mul_one, ZMod.natCast_zmod_val] at h
    simpa using h
  · have hB : ∀ a : ZMod p, ∃ x : aux_decl_438 u, x.1 ∈ aux_sym_4696 χ ∧ (a ≠ 0 → aux_sym_569 hu τ a x - x ∉ P) := by
      intro a
      by_cases ha : a = 0
      · exact ⟨1, one_mem _, fun h => (h ha).elim⟩
      · by_contra aux_sym_8036
        exact hA ⟨a, ha, fun x hx => by by_contra h; exact aux_sym_8036 ⟨x, hx, fun _ => h⟩⟩
    choose x hxL hxP using hB
    choose c h_step_45287 h_step_48520 using fun a => hres (aux_sym_569 hu τ a (x a))
    obtain ⟨z, hz⟩ : ∃ z : aux_decl_438 u, z = ∏ a ∈ Finset.univ.erase (0 : ZMod p), (x a - c a) :=
      ⟨_, rfl⟩
    have h_step_1920 : ∀ a b : ZMod p, aux_sym_569 hu τ b (c a) = c a := fun a b =>
      Subtype.ext ((aux_sym_5096 (τ ^ b.val).2).2.2 _ (h_step_45287 a))
    have aux_sym_10160 : ∀ a, (c a).1 ∈ aux_sym_4696 χ := fun a => mem_of_zmod_lem fun g => (aux_sym_5096 g.2).2.2 _ (h_step_45287 a)
    have h_step_45742 : z.1 ∈ aux_sym_4696 χ := by
      have aux_sym_10234 : z.1 = ∏ a ∈ Finset.univ.erase (0 : ZMod p), ((x a).1 - (c a).1) := by
        rw [hz]; exact map_prod (aux_decl_438 u).val (fun a => x a - c a) _
      rw [aux_sym_10234]
      exact prod_mem fun a _ => sub_mem (hxL a) (aux_sym_10160 a)
    have hsum := hP z h_step_45742
    have h_step_12338 : ∀ b ∈ Finset.univ.erase (0 : ZMod p), aux_sym_569 hu τ b z ∈ P := by
      intro b hb
      have ht : aux_sym_569 hu τ b z = ∏ a ∈ Finset.univ.erase (0 : ZMod p), (aux_sym_569 hu τ b (x a) - c a) := by
        rw [hz]
        exact (map_prod (aux_sym_569 hu τ b).toMonoidHom _ _).trans
          (Finset.prod_congr rfl fun a _ => by
            show aux_sym_569 hu τ b (x a - c a) = _
            rw [RingHom.map_sub, h_step_1920])
      rw [ht, ← Finset.mul_prod_erase _ _ hb]
      exact P.mul_mem_right _ (h_step_48520 b)
    have h0 : aux_sym_569 hu τ 0 z = z := Subtype.ext (by
      show (τ ^ (0 : ZMod p).val : aux_sym_4581 s).1 z.1 = z.1
      rw [ZMod.val_zero, pow_zero]; rfl)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), h0] at hsum
    have h_step_7754 : z ∈ P := by
      have := P.sub_mem hsum (Ideal.sum_mem _ h_step_12338)
      rwa [add_sub_cancel_right] at this
    rw [hz] at h_step_7754
    obtain ⟨a, ha, h_step_42067⟩ := Ideal.IsPrime.prod_mem_iff.mp h_step_7754
    apply hxP a (Finset.ne_of_mem_erase ha)
    have := P.sub_mem (h_step_48520 a) h_step_42067
    rwa [sub_sub_sub_cancel_right] at this

lemma aux_lem_23307 (hconj : AuxNs446) (hloc : idealDef_4) [Fact p.Prime] [CharP k p]
    {χ : aux_sym_4581 s →* Multiplicative (ZMod p)} {u : AuxNs101 k} (hu : u = aux_sym_353 k ∨ u = (aux_sym_353 k)⁻¹)
    (hunr : auxDef_173 χ) {τ : aux_sym_4581 s} (hτ : χ τ = Multiplicative.ofAdd 1) :
    ∃ z ∈ aux_decl_438 u, z ∈ aux_sym_4696 χ ∧ ∑ a : ZMod p, aux_sym_4629 τ z a = 1 := by
  by_contra aux_sym_8036
  have h1 : (1 : aux_decl_130 s hu) ∉ idealRingHomZmodDef_3 hu χ τ := by
    intro h
    obtain ⟨z, hz, h⟩ : ∃ z : aux_decl_438 u, z.1 ∈ aux_sym_4696 χ ∧
        ∑ b : ZMod p, aux_sym_569 hu τ b z = (1 : aux_decl_130 s hu).1 := h
    refine aux_sym_8036 ⟨z.1, z.2, hz, ?_⟩
    have := congrArg Subtype.val h
    simpa [aux_sym_569] using this
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal _ ((Ideal.ne_top_iff_one _).mpr h1)
  have : Algebra.IsIntegral (aux_decl_130 s hu) (aux_decl_438 u) := by
    constructor; intro x
    obtain ⟨f, hf, hfx⟩ := Algebra.IsIntegral.isIntegral (R := Algebra.adjoin k {u}) x
    refine ⟨f.map (algebraMap (Algebra.adjoin k {u}) (aux_decl_130 s hu)), hf.map _, ?_⟩
    rw [Polynomial.eval₂_map]; exact hfx
  obtain ⟨P, hP, h_step_1237⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral m
    (fun r hr => by
      have : (r : aux_decl_438 u) = 0 := hr
      rw [show r = 0 from Subtype.ext this]; exact zero_mem _)
  refine of_ideal_zmod_lem hconj hloc hu hunr hτ P fun z hz => ?_
  have hr : ∀ g : aux_sym_4581 s,
      g.1 (∑ b : ZMod p, aux_sym_569 hu τ b z).1 = (∑ b : ZMod p, aux_sym_569 hu τ b z).1 := by
    intro g
    have hs : (∑ b : ZMod p, aux_sym_569 hu τ b z).1 = ∑ b : ZMod p, aux_sym_4629 τ z.1 b := by
      rw [AddSubmonoidClass.coe_finsetSum]; rfl
    rw [hs, map_sum]
    simp only [eq_of_zmod_prime_lem_2 hτ hz]
    exact Fintype.sum_equiv (Equiv.addLeft _) _ _ (fun _ => rfl)
  have hmem : (⟨∑ b : ZMod p, aux_sym_569 hu τ b z, hr⟩ : aux_decl_130 s hu) ∈ idealRingHomZmodDef_3 hu χ τ := ⟨z, hz, rfl⟩
  have := hIm hmem
  rw [← h_step_1237] at this
  exact this

lemma aux_decl_21 (hconj : AuxNs446) (hloc : idealDef_4) [Fact p.Prime] [CharP k p]
    {χ : aux_sym_4581 s →* Multiplicative (ZMod p)} {u : AuxNs101 k} (hu : u = aux_sym_353 k ∨ u = (aux_sym_353 k)⁻¹)
    (hunr : auxDef_173 χ) :
    ∃ y ∈ aux_decl_438 u, ∀ σ : aux_sym_4581 s, σ.1 y - y = ((χ σ).toAdd.val : ℕ) := by
  have : CharP (AuxNs101 k) p := charP_of_injective_algebraMap (algebraMap k (AuxNs101 k)).injective p
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  by_cases aux_sym_8846 : ∀ g, χ g = 1
  · exact ⟨0, zero_mem _, fun σ => by simp [aux_sym_8846 σ]⟩
  simp only [not_forall] at aux_sym_8846
  obtain ⟨aux_sym_6713, hg0⟩ := aux_sym_8846
  have ha : Multiplicative.toAdd (χ aux_sym_6713) ≠ 0 := fun h =>
    hg0 (by simpa using congrArg Multiplicative.ofAdd h)
  obtain ⟨τ, hτ⟩ : ∃ τ, χ τ = Multiplicative.ofAdd 1 := by
    refine ⟨aux_sym_6713 ^ (Multiplicative.toAdd (χ aux_sym_6713))⁻¹.val, ?_⟩
    rw [map_pow]
    change Multiplicative.ofAdd
      ((Multiplicative.toAdd (χ aux_sym_6713))⁻¹.val • Multiplicative.toAdd (χ aux_sym_6713)) = _
    rw [nsmul_eq_mul, ZMod.natCast_zmod_val, inv_mul_cancel₀ ha]
  obtain ⟨z, h_step_3067, h_step_45742, hT⟩ := aux_lem_23307 hconj hloc hu hunr hτ
  let c : ZMod p →+* AuxNs101 k := ZMod.castHom dvd_rfl (AuxNs101 k)
  refine ⟨-∑ a : ZMod p, c a * aux_sym_4629 τ z a, ?_, fun σ => ?_⟩
  · refine neg_mem (Subalgebra.sum_mem _ fun a _ => Subalgebra.mul_mem _ ?_ ?_)
    · rw [ZMod.castHom_apply, ← ZMod.natCast_val]; exact Subalgebra.natCast_mem _ _
    · exact aux_mem_lem_23 (eq_of_alg_hom_lem_173 hu (aux_sym_5096 (τ ^ a.val).2).1) h_step_3067
  · set j := Multiplicative.toAdd (χ σ)
    rw [map_neg, map_sum]
    simp only [map_mul, eq_of_zmod_prime_lem_2 hτ h_step_45742]
    have hc : ∀ a, σ.1 (c a) = c a := fun a => by
      rw [ZMod.castHom_apply, ← ZMod.natCast_val, map_natCast]
    simp only [hc]
    have aux_sym_8919 : ∑ a : ZMod p, c a * aux_sym_4629 τ z (j + a) = ∑ b : ZMod p, c (b - j) * aux_sym_4629 τ z b :=
      Fintype.sum_equiv (Equiv.addLeft j) _ _ (fun a => by simp)
    rw [aux_sym_8919, ZMod.natCast_val]
    simp only [map_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hT]
    change _ = c j
    ring

end AuxNs6606

theorem AuxNs6606 : auxDef_2793 := by
  intro hconj hloc k _ p _ _ s χ u hu hunr
  exact AuxNs6606.aux_decl_21 hconj hloc hu hunr

end aux_sym_5167.aux_sym_6953.aux_sym_8254
