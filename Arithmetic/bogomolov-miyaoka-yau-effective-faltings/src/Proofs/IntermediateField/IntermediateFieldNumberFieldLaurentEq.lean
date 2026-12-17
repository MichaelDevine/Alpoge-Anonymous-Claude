import Proofs.General.AuxDefs38

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

namespace AuxNs4778
open scoped LaurentSeries

variable {F K : Type} [Field F] [Field K] [Algebra F K] {j : K →ₐ[F] F⸨X⸩} {g : ℕ}
  {w : AbsoluteValue F ℝ} {ι : regularOff_2 j →ₐ[F] F⸨X⸩} {μ : F}

theorem aux_eq_lem_17 (c : F) (a : regularOff_2 j) : ι (c • a) = c • ι a := by
  rw [Algebra.smul_def, map_mul, AlgHom.commutes, aux_sym_7962.AuxNs3968.laurent_alg_hom_eq_lem_5]

theorem aux_decl_332 (h : AuxNs2932 g w ι μ) {k : ℕ} (hk : k ∈ Set.Icc (2 * g) (4 * g)) :
    ∃ a : regularOff_2 j, (ι a).order = -(k : ℤ) ∧ (ι a).leadingCoeff = 1 ∧
      ∀ n, w ((ι a).coeff n) ≤ 1 := by
  have key : ∀ f ∈ Submodule.span F (Set.range ι), ∃ a, ι a = f := fun f hf => by
    induction hf using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => exact ⟨0, map_zero ι⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, map_add ι a b⟩
    | smul c x _ hx =>
      obtain ⟨a, rfl⟩ := hx
      exact ⟨c • a, aux_eq_lem_17 c a⟩
  obtain ⟨f, hf, ord, lead, int⟩ := h.2.2 k hk
  obtain ⟨a, rfl⟩ := key f hf
  exact ⟨a, ord, lead, int⟩

theorem le_of_subalgebra_coeff_lem (hg : 0 < g) (h : AuxNs2932 g w ι μ) {O : ValuationSubring F}
    (B : Subalgebra O.toSubring (regularOff_2 j)) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) :
    ∀ k : ℕ, 2 * g ≤ k → ∃ a ∈ B, (ι a).order = -(k : ℤ) ∧ (ι a).leadingCoeff = 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    by_cases hk' : k ≤ 4 * g
    · obtain ⟨a, ord, lead, int⟩ := aux_decl_332 h ⟨hk, hk'⟩
      exact ⟨a, (hB a).2 int, ord, lead⟩
    · obtain ⟨a, ha, ord, lead⟩ := ih (k - 2 * g) (by omega) (by omega)
      obtain ⟨b, h_step_6036, h_step_26151, int⟩ := aux_decl_332 h (k := 2 * g) ⟨le_rfl, by omega⟩
      refine ⟨a * b, B.mul_mem ha ((hB b).2 int), ?_, ?_⟩
      · rw [map_mul,
          HahnSeries.order_mul_of_ne_zero (by rw [lead, h_step_26151, one_mul]; exact one_ne_zero),
          ord, h_step_6036]
        omega
      · rw [map_mul, HahnSeries.leadingCoeff_mul, lead, h_step_26151, one_mul]

theorem aux_mem_lem_1893 {O : ValuationSubring F} (B : Subalgebra O.toSubring (regularOff_2 j))
    (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) (c : F) (b : regularOff_2 j)
    (hb : ∀ m, w ((ι b).coeff m) ≤ w c) : c⁻¹ • b ∈ B := by
  rw [hB]
  intro m
  rw [aux_eq_lem_17, HahnSeries.coeff_smul, smul_eq_mul, map_mul, map_inv₀]
  exact inv_mul_le_one_of_le₀ (hb m) (w.nonneg c)

section
variable {O : ValuationSubring F} {B : Subalgebra O.toSubring (regularOff_2 j)}

def ringHomDef_94 {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) : R⸨X⸩ →+* S⸨X⸩ where
  toFun y := y.map ρ
  map_one' := HahnSeries.map_one ρ.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul ρ.toNonUnitalRingHom
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

theorem injective_of_ring_hom_lem_11 {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S)
    (h : Function.Injective ρ) : Function.Injective (ringHomDef_94 ρ) := fun x y e => by
  ext n
  exact h (congrArg (fun z : S⸨X⸩ => z.coeff n) e)

def lift (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) (b : B) :
    O⸨X⸩ where
  coeff n := ⟨(ι b.1).coeff n, (hO _).2 ((hB b.1).1 b.2 n)⟩
  isPWO_support' := (ι b.1).isPWO_support.mono fun _ hn h0 => hn (Subtype.ext h0)

variable (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1)

include hO hB in
theorem aux_eq_lem_14207 (b : B) : ringHomDef_94 O.subtype (lift hO hB b) = ι b.1 := by
  ext n
  rfl

def ring_hom_aux : B →+* O⸨X⸩ where
  toFun := lift hO hB
  map_one' := injective_of_ring_hom_lem_11 O.subtype Subtype.val_injective (by
    rw [aux_eq_lem_14207, map_one]; exact map_one ι)
  map_mul' a b := injective_of_ring_hom_lem_11 O.subtype Subtype.val_injective (by
    rw [map_mul, aux_eq_lem_14207, aux_eq_lem_14207, aux_eq_lem_14207]; exact map_mul ι a.1 b.1)
  map_zero' := injective_of_ring_hom_lem_11 O.subtype Subtype.val_injective (by
    rw [aux_eq_lem_14207, map_zero]; exact map_zero ι)
  map_add' a b := injective_of_ring_hom_lem_11 O.subtype Subtype.val_injective (by
    rw [map_add, aux_eq_lem_14207, aux_eq_lem_14207, aux_eq_lem_14207]; exact map_add ι a.1 b.1)

def aux_sym_27 : B →+* (IsLocalRing.ResidueField O)⸨X⸩ :=
  (ringHomDef_94 (IsLocalRing.residue O)).comp (ring_hom_aux hO hB)

include hO hB in
theorem local_ring_coeff_eq_lem_2 (b : B) (n : ℤ) :
    (aux_sym_27 hO hB b).coeff n = IsLocalRing.residue O ⟨(ι b.1).coeff n, (hO _).2 ((hB b.1).1 b.2 n)⟩ :=
  rfl

end

section
variable {O : ValuationSubring F} {B : Subalgebra O.toSubring (regularOff_2 j)}
  (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1)

include hO in
theorem local_ring_iff_lem (x : O) : x ∈ IsLocalRing.maximalIdeal O ↔ w x.1 < 1 := by
  have hx : w x.1 ≤ 1 := (hO _).1 x.2
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro h
    refine lt_of_le_of_ne hx fun e => h ?_
    have h0 : x.1 ≠ 0 := fun h0 => by rw [h0, map_zero] at e; exact zero_ne_one e
    have hi : x.1⁻¹ ∈ O := (hO _).2 (by rw [map_inv₀, e, inv_one])
    exact IsUnit.of_mul_eq_one (⟨_, hi⟩ : O) (Subtype.ext (mul_inv_cancel₀ h0))
  · rintro h ⟨u, hu⟩
    have e : w (u : O).1 * w (u⁻¹ : Oˣ).1.1 = 1 := by
      rw [← map_mul, ← Subring.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      exact w.map_one
    have h1 : w (u⁻¹ : Oˣ).1.1 ≤ 1 := (hO _).1 (u⁻¹ : Oˣ).1.2
    rw [hu] at e
    have h2 : w x.1 * w (u⁻¹ : Oˣ).1.1 < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right (w.nonneg _) h1) h
    exact (ne_of_lt h2) e

include hO hB in
theorem aux_lem_5454 (b : B) : aux_sym_27 hO hB b = 0 ↔ ∀ n, w ((ι b.1).coeff n) < 1 := by
  constructor
  · intro h n
    have := congrArg (fun z : (IsLocalRing.ResidueField O)⸨X⸩ => z.coeff n) h
    simp only [local_ring_coeff_eq_lem_2, HahnSeries.coeff_zero] at this
    exact (local_ring_iff_lem hO _).1 ((IsLocalRing.residue_eq_zero_iff _).1 this)
  · intro h
    ext n
    rw [local_ring_coeff_eq_lem_2, HahnSeries.coeff_zero]
    exact (IsLocalRing.residue_eq_zero_iff _).2 ((local_ring_iff_lem hO _).2 (h n))

include hB in
theorem aux_lem_590 (c : F) (hc : w c ≤ 1) {b : regularOff_2 j} (hb : b ∈ B) : c • b ∈ B := by
  rw [hB] at hb ⊢
  intro m
  rw [aux_eq_lem_17, HahnSeries.coeff_smul, smul_eq_mul, map_mul]
  exact (mul_le_of_le_one_left (w.nonneg _) hc).trans (hb m)

end

section
variable {O : ValuationSubring F} {B : Subalgebra O.toSubring (regularOff_2 j)}
  (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1)
  [IsDiscreteValuationRing O] {ϖ : O}

omit [IsDiscreteValuationRing O] in
include hO in
theorem aux_lt_lem_470 (hϖ : Irreducible ϖ) : w ϖ.1 < 1 :=
  (local_ring_iff_lem hO ϖ).1 ((IsLocalRing.mem_maximalIdeal _).2 hϖ.not_isUnit)

include hO hB in
theorem aux_mem_lem_2396 (hϖ : Irreducible ϖ) {b : regularOff_2 j} (hb : b ∈ B)
    (h0 : aux_sym_27 hO hB ⟨b, hb⟩ = 0) : (ϖ.1)⁻¹ • b ∈ B := by
  refine aux_mem_lem_1893 B hB _ b fun m => ?_
  have hm := (local_ring_iff_lem hO ⟨(ι b).coeff m, (hO _).2 ((hB b).1 hb m)⟩).2
    ((aux_lem_5454 hO hB ⟨b, hb⟩).1 h0 m)
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ,
    Ideal.mem_span_singleton'] at hm
  obtain ⟨y, hy⟩ := hm
  have e : (ι b).coeff m = y.1 * ϖ.1 := (congrArg Subtype.val hy).symm
  rw [e, map_mul]
  exact mul_le_of_le_one_left (w.nonneg _) ((hO _).1 y.2)

include hO hB in
theorem aux_lem_19711 (hϖ : Irreducible ϖ)
    (h_step_26873 : Submodule.span F (B : Set (regularOff_2 j)) = ⊤) (a : regularOff_2 j) :
    ∃ m : ℕ, (ϖ.1 ^ m) • a ∈ B := by
  have aux_sym_9569 : ∀ k : ℕ, w (ϖ.1 ^ k) ≤ 1 := fun k => by
    rw [map_pow]; exact pow_le_one₀ (w.nonneg _) (aux_lt_lem_470 hO hϖ).le
  have ha : a ∈ Submodule.span F (B : Set (regularOff_2 j)) := h_step_26873 ▸ Submodule.mem_top
  induction ha using Submodule.span_induction with
  | mem x hx => exact ⟨0, by rw [pow_zero, one_smul]; exact hx⟩
  | zero => exact ⟨0, by rw [smul_zero]; exact B.zero_mem⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨m', hm'⟩ := hy
    refine ⟨m + m', ?_⟩
    have e : ϖ.1 ^ (m + m') • (x + y) = ϖ.1 ^ m' • (ϖ.1 ^ m • x) + ϖ.1 ^ m • (ϖ.1 ^ m' • y) := by
      rw [smul_add, smul_smul, smul_smul, ← pow_add, ← pow_add, add_comm m' m]
    rw [e]
    exact B.add_mem (aux_lem_590 hB _ (aux_sym_9569 _) hm) (aux_lem_590 hB _ (aux_sym_9569 _) hm')
  | smul c x _ hx =>
    obtain ⟨m, hm⟩ := hx
    by_cases hc : w c ≤ 1
    · refine ⟨m, ?_⟩
      rw [smul_comm]
      exact aux_lem_590 hB _ hc hm
    · have c0 : c ≠ 0 := fun e => hc (by rw [e, map_zero]; exact zero_le_one)
      have ci : c⁻¹ ∈ O := (hO _).2 (by
        rw [map_inv₀]; exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 hc)))
      have h_step_28087 : (⟨c⁻¹, ci⟩ : O) ≠ 0 := fun e => inv_ne_zero c0 (congrArg Subtype.val e)
      obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h_step_28087 hϖ
      have hu' : c⁻¹ = (u : O).1 * ϖ.1 ^ k := congrArg Subtype.val hu
      have u0 : (u : O).1 ≠ 0 := fun e => by
        rw [e, zero_mul] at hu'; exact inv_ne_zero c0 hu'
      refine ⟨m + k, ?_⟩
      have e : ϖ.1 ^ (m + k) • (c • x) = ((u : O).1)⁻¹ • (ϖ.1 ^ m • x) := by
        rw [smul_smul, smul_smul]
        congr 1
        have : c = ((u : O).1 * ϖ.1 ^ k)⁻¹ := by rw [← hu', inv_inv]
        have p0 : ϖ.1 ≠ 0 := fun e => hϖ.ne_zero (Subtype.ext e)
        rw [this, pow_add]
        field_simp
      rw [e]
      refine aux_lem_590 hB _ ?_ hm
      have hu1 : ((u⁻¹ : Oˣ) : O).1 = ((u : O).1)⁻¹ :=
        eq_inv_of_mul_eq_one_left (by
          rw [← Subring.coe_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]; rfl)
      rw [← hu1]
      exact (hO _).1 ((u⁻¹ : Oˣ) : O).2

include hO hB in
theorem aux_mem_lem_247 (hϖ : Irreducible ϖ)
    (h_step_26873 : Submodule.span F (B : Set (regularOff_2 j)) = ⊤) {a d : regularOff_2 j} (hd : d ∈ B)
    (aux_sym_6653 : aux_sym_27 hO hB ⟨d, hd⟩ ≠ 0) (aux_sym_5150 : a * d ∈ B) : a ∈ B := by
  classical
  have ex := aux_lem_19711 hO hB hϖ h_step_26873 a
  obtain ⟨m, hm, aux_sym_2099⟩ : ∃ m, ϖ.1 ^ m • a ∈ B ∧ ∀ k < m, ϖ.1 ^ k • a ∉ B :=
    ⟨Nat.find ex, Nat.find_spec ex, fun k hk => Nat.find_min ex hk⟩
  have p0 : ϖ.1 ≠ 0 := fun e => hϖ.ne_zero (Subtype.ext e)
  have aux_sym_9569 : ∀ k : ℕ, w (ϖ.1 ^ k) ≤ 1 := fun k => by
    rw [map_pow]; exact pow_le_one₀ (w.nonneg _) (aux_lt_lem_470 hO hϖ).le
  rcases Nat.eq_zero_or_pos m with h | h
  · rw [h, pow_zero, one_smul] at hm
    exact hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have aux_sym_989 : aux_sym_27 hO hB ⟨_, hm⟩ ≠ 0 := by
    intro h0
    have := aux_mem_lem_2396 hO hB hϖ hm h0
    rw [smul_smul, pow_succ, mul_comm (ϖ.1 ^ k), ← mul_assoc, inv_mul_cancel₀ p0, one_mul] at this
    exact aux_sym_2099 k (by omega) this
  refine absurd ?_ (mul_ne_zero aux_sym_989 aux_sym_6653)
  rw [← map_mul]
  have e : (⟨_, hm⟩ * ⟨d, hd⟩ : B) = ⟨ϖ.1 ^ (k + 1) • (a * d), aux_lem_590 hB _ (aux_sym_9569 _) aux_sym_5150⟩ :=
    Subtype.ext (smul_mul_assoc _ _ _)
  rw [e, aux_lem_5454]
  intro n
  rw [aux_eq_lem_17, HahnSeries.coeff_smul, smul_eq_mul, map_mul, map_pow]
  calc w ϖ.1 ^ (k + 1) * w ((ι (a * d)).coeff n) ≤ w ϖ.1 ^ (k + 1) * 1 :=
        mul_le_mul_of_nonneg_left ((hB _).1 aux_sym_5150 n) (pow_nonneg (w.nonneg _) _)
    _ < 1 := by
        rw [mul_one]; exact pow_lt_one₀ (w.nonneg _) (aux_lt_lem_470 hO hϖ) (by omega)

end

section
variable {O : ValuationSubring F} {B : Subalgebra O.toSubring (regularOff_2 j)}
  (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1)
  [IsDiscreteValuationRing O] {ϖ : O}

omit [IsDiscreteValuationRing O] in
theorem aux_ne_zero_lem_612 {b d : regularOff_2 j} (hb : b ∈ B) (hd : d ∈ B) (aux_sym_989 : aux_sym_27 hO hB ⟨b, hb⟩ ≠ 0)
    (aux_sym_6653 : aux_sym_27 hO hB ⟨d, hd⟩ ≠ 0) : aux_sym_27 hO hB ⟨b * d, B.mul_mem hb hd⟩ ≠ 0 := by
  change aux_sym_27 hO hB (⟨b, hb⟩ * ⟨d, hd⟩) ≠ 0
  rw [map_mul]
  exact mul_ne_zero aux_sym_989 aux_sym_6653

include hO hB in
theorem aux_sym_314 (hϖ : Irreducible ϖ) (hι : Function.Injective ι) {b : regularOff_2 j} (hb : b ∈ B)
    (aux_sym_3389 : b ≠ 0) : ∃ (k : ℕ) (b' : regularOff_2 j) (hb' : b' ∈ B), aux_sym_27 hO hB ⟨b', hb'⟩ ≠ 0 ∧
      b = ϖ.1 ^ k • b' := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, (ι b).coeff n ≠ 0 := by
    by_contra! h
    exact aux_sym_3389 (hι (by rw [map_zero]; ext n; rw [h n, HahnSeries.coeff_zero]))
  have hpos : 0 < w ((ι b).coeff n) := w.pos hn
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hpos (aux_lt_lem_470 hO hϖ)
  let P : ℕ → Prop := fun k => ∃ b' ∈ B, b = ϖ.1 ^ k • b'
  have bound : ∀ k, P k → k < N := fun k ⟨b', hb', e⟩ => by
    by_contra! hk
    have h1 : w ((ι b).coeff n) ≤ w ϖ.1 ^ k := by
      rw [e, aux_eq_lem_17, HahnSeries.coeff_smul, smul_eq_mul, map_mul, map_pow]
      exact mul_le_of_le_one_right (pow_nonneg (w.nonneg _) _) ((hB _).1 hb' n)
    have h2 : w ϖ.1 ^ k ≤ w ϖ.1 ^ N :=
      pow_le_pow_of_le_one (w.nonneg _) (aux_lt_lem_470 hO hϖ).le hk
    exact absurd (h1.trans h2) (not_le.2 hN)
  have P0 : P 0 := ⟨b, hb, by rw [pow_zero, one_smul]⟩
  obtain ⟨b', hb', e⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le N) P0
  refine ⟨_, b', hb', fun h0 => ?_, e⟩
  have p0 : ϖ.1 ≠ 0 := fun e => hϖ.ne_zero (Subtype.ext e)
  have aux_sym_918 : P (Nat.findGreatest P N + 1) := ⟨_, aux_mem_lem_2396 hO hB hϖ hb' h0, by
    rw [smul_smul, pow_succ, mul_assoc, mul_inv_cancel₀ p0, mul_one]; exact e⟩
  have := Nat.le_findGreatest (bound _ aux_sym_918).le aux_sym_918
  omega

end

section
variable {O : ValuationSubring F} {B : Subalgebra O.toSubring (regularOff_2 j)}
  (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1)
  [IsDiscreteValuationRing O] {ϖ : O}

omit [IsDiscreteValuationRing O] in
theorem laurent_alg_hom_eq_lem_3 (r : F) (x : regularOff_2 j) :
    ((r • x : regularOff_2 j) : F⸨X⸩) = algebraMap F F⸨X⸩ r * x := by
  rw [Algebra.smul_def]
  rfl

omit [IsDiscreteValuationRing O] in
theorem aux_ne_zero_lem_790 : aux_sym_27 hO hB ⟨1, B.one_mem⟩ ≠ 0 := by
  change aux_sym_27 hO hB 1 ≠ 0
  rw [map_one]
  exact one_ne_zero

def AuxNs1967 (f : K) : Prop := ∃ (b d : regularOff_2 j) (_ : b ∈ B) (hd : d ∈ B),
  aux_sym_27 hO hB ⟨d, hd⟩ ≠ 0 ∧ j f * d = b

def auxDef_2025 (hϖ : Irreducible ϖ) (hι : Function.Injective ι)
    (h_step_26873 : Submodule.span F (B : Set (regularOff_2 j)) = ⊤)
    (h_step_43002 : ∀ f : K, ∃ c : K, c ≠ 0 ∧ j c ∈ regularOff_2 j ∧ j (c * f) ∈ regularOff_2 j) :
    ValuationSubring K where
  carrier := {f | AuxNs1967 hO hB f}
  mul_mem' := by
    rintro f f' ⟨b, d, hb, hd, aux_sym_6653, e⟩ ⟨b', d', hb', hd', h_step_20583, e'⟩
    refine ⟨b * b', d * d', B.mul_mem hb hb', B.mul_mem hd hd',
      aux_ne_zero_lem_612 hO hB hd hd' aux_sym_6653 h_step_20583, ?_⟩
    simp only [map_mul, MulMemClass.coe_mul]
    rw [← e, ← e']
    ring
  one_mem' := ⟨1, 1, B.one_mem, B.one_mem, aux_ne_zero_lem_790 hO hB, by simp⟩
  add_mem' := by
    rintro f f' ⟨b, d, hb, hd, aux_sym_6653, e⟩ ⟨b', d', hb', hd', h_step_20583, e'⟩
    refine ⟨b * d' + b' * d, d * d', B.add_mem (B.mul_mem hb hd') (B.mul_mem hb' hd),
      B.mul_mem hd hd', aux_ne_zero_lem_612 hO hB hd hd' aux_sym_6653 h_step_20583, ?_⟩
    simp only [map_add, MulMemClass.coe_mul, AddMemClass.coe_add]
    rw [← e, ← e']
    ring
  zero_mem' := ⟨0, 1, B.zero_mem, B.one_mem, aux_ne_zero_lem_790 hO hB, by simp⟩
  neg_mem' := by
    rintro f ⟨b, d, hb, hd, aux_sym_6653, e⟩
    refine ⟨-b, d, B.neg_mem hb, hd, aux_sym_6653, ?_⟩
    simp only [map_neg, NegMemClass.coe_neg]
    rw [← e]
    ring
  mem_or_inv_mem' := by
    intro f
    by_cases aux_sym_1305 : f = 0
    · exact Or.inl ⟨0, 1, B.zero_mem, B.one_mem, aux_ne_zero_lem_790 hO hB, by simp [aux_sym_1305]⟩
    obtain ⟨c, c0, hc, hcf⟩ := h_step_43002 f
    have p0 : ϖ.1 ≠ 0 := fun e => hϖ.ne_zero (Subtype.ext e)
    have aux_sym_9569 : ∀ k : ℕ, w (ϖ.1 ^ k) ≤ 1 := fun k => by
      rw [map_pow]; exact pow_le_one₀ (w.nonneg _) (aux_lt_lem_470 hO hϖ).le
    have P0 : algebraMap F F⸨X⸩ ϖ.1 ≠ 0 := (map_ne_zero _).2 p0
    have aux_sym_8001 : j f ≠ 0 := (map_ne_zero _).2 aux_sym_1305
    have h_step_31886 : j c ≠ 0 := (map_ne_zero _).2 c0
    obtain ⟨m₁, h₁⟩ := aux_lem_19711 hO hB hϖ h_step_26873 ⟨j c, hc⟩
    obtain ⟨m₂, h₂⟩ := aux_lem_19711 hO hB hϖ h_step_26873 ⟨j (c * f), hcf⟩
    have hd₀ : ϖ.1 ^ (m₂ + m₁) • (⟨j c, hc⟩ : regularOff_2 j) ∈ B := by
      rw [pow_add, ← smul_smul]; exact aux_lem_590 hB _ (aux_sym_9569 _) h₁
    have hb₀ : ϖ.1 ^ (m₁ + m₂) • (⟨j (c * f), hcf⟩ : regularOff_2 j) ∈ B := by
      rw [pow_add, ← smul_smul]; exact aux_lem_590 hB _ (aux_sym_9569 _) h₂
    have h_step_48754 : ϖ.1 ^ (m₂ + m₁) • (⟨j c, hc⟩ : regularOff_2 j) ≠ 0 := fun e => by
      have := congrArg Subtype.val e
      rw [laurent_alg_hom_eq_lem_3] at this
      exact mul_ne_zero ((map_ne_zero _).2 (pow_ne_zero _ p0)) h_step_31886 this
    have h_step_42361 : ϖ.1 ^ (m₁ + m₂) • (⟨j (c * f), hcf⟩ : regularOff_2 j) ≠ 0 := fun e => by
      have := congrArg Subtype.val e
      rw [laurent_alg_hom_eq_lem_3] at this
      exact mul_ne_zero ((map_ne_zero _).2 (pow_ne_zero _ p0))
        ((map_ne_zero _).2 (mul_ne_zero c0 aux_sym_1305)) this
    obtain ⟨k, d', hd', h_step_25613, aux_sym_7311⟩ := aux_sym_314 hO hB hϖ hι hd₀ h_step_48754
    obtain ⟨l, b', hb', h_step_49532, aux_sym_8738⟩ := aux_sym_314 hO hB hϖ hι hb₀ h_step_42361
    have h_step_19130 := congrArg Subtype.val aux_sym_7311
    have eb' := congrArg Subtype.val aux_sym_8738
    rw [laurent_alg_hom_eq_lem_3, laurent_alg_hom_eq_lem_3] at h_step_19130 eb'
    simp only [map_pow] at h_step_19130 eb'
    have E : j f * ((algebraMap F F⸨X⸩ ϖ.1) ^ k * d') = (algebraMap F F⸨X⸩ ϖ.1) ^ l * b' := by
      rw [← h_step_19130, ← eb', add_comm m₂ m₁, map_mul]
      ring
    rcases le_or_gt k l with aux_sym_8910 | aux_sym_8910
    · obtain ⟨t, rfl⟩ : ∃ t, l = k + t := ⟨l - k, by omega⟩
      refine Or.inl ⟨ϖ.1 ^ t • b', d', aux_lem_590 hB _ (aux_sym_9569 _) hb', hd', h_step_25613, ?_⟩
      rw [laurent_alg_hom_eq_lem_3, map_pow]
      apply mul_left_cancel₀ (pow_ne_zero k P0)
      rw [pow_add] at E
      linear_combination E
    · obtain ⟨t, rfl⟩ : ∃ t, k = l + t := ⟨k - l, by omega⟩
      refine Or.inr ⟨ϖ.1 ^ t • d', b', aux_lem_590 hB _ (aux_sym_9569 _) hd', hb', h_step_49532, ?_⟩
      rw [laurent_alg_hom_eq_lem_3, map_pow, map_inv₀, inv_mul_eq_iff_eq_mul₀ aux_sym_8001]
      apply mul_left_cancel₀ (pow_ne_zero l P0)
      rw [pow_add] at E
      linear_combination -E

include hO hB in
theorem iff_of_submodule_lem_22 (hϖ : Irreducible ϖ) (hι : Function.Injective ι)
    (h_step_26873 : Submodule.span F (B : Set (regularOff_2 j)) = ⊤)
    (h_step_43002 : ∀ f : K, ∃ c : K, c ≠ 0 ∧ j c ∈ regularOff_2 j ∧ j (c * f) ∈ regularOff_2 j)
    (f : K) (a : regularOff_2 j) (e : j f = a) : a ∈ B ↔ f ∈ auxDef_2025 hO hB hϖ hι h_step_26873 h_step_43002 := by
  constructor
  · intro ha
    exact ⟨a, 1, ha, B.one_mem, aux_ne_zero_lem_790 hO hB, by simp [e]⟩
  · rintro ⟨b, d, hb, hd, aux_sym_6653, e'⟩
    refine aux_mem_lem_247 hO hB hϖ h_step_26873 hd aux_sym_6653 ?_
    have : a * d = b := Subtype.ext (by rw [MulMemClass.coe_mul, ← e, e'])
    rw [this]
    exact hb

omit [IsDiscreteValuationRing O] in
include hB in
theorem alg_hom_iff_lem_68 (c : F) : algebraMap F (regularOff_2 j) c ∈ B ↔ w c ≤ 1 := by
  rw [hB, ι.commutes, aux_sym_7962.AuxNs3968.laurent_alg_hom_eq_lem_28]
  constructor
  · intro h
    simpa using h 0
  · intro h m
    by_cases hm : m = 0
    · subst hm; simpa using h
    · rw [HahnSeries.coeff_single_of_ne hm, map_zero]
      exact zero_le_one

include hO hB in
theorem alg_hom_iff_of_submodule_lem (hϖ : Irreducible ϖ) (hι : Function.Injective ι)
    (h_step_26873 : Submodule.span F (B : Set (regularOff_2 j)) = ⊤)
    (h_step_43002 : ∀ f : K, ∃ c : K, c ≠ 0 ∧ j c ∈ regularOff_2 j ∧ j (c * f) ∈ regularOff_2 j) (c : F) :
    algebraMap F K c ∈ auxDef_2025 hO hB hϖ hι h_step_26873 h_step_43002 ↔ w c ≤ 1 := by
  rw [← iff_of_submodule_lem_22 hO hB hϖ hι h_step_26873 h_step_43002 _ (algebraMap F (regularOff_2 j) c)
    (j.commutes c), alg_hom_iff_lem_68 hB]

end

section
open IsLocalRing
variable {O : ValuationSubring F} {B : Subalgebra O.toSubring (regularOff_2 j)}
  (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1)

include hO hB in
theorem aux_sym_6228 (c : O) (hc : algebraMap F (regularOff_2 j) c.1 ∈ B) :
    aux_sym_27 hO hB ⟨_, hc⟩ = algebraMap (ResidueField O) (ResidueField O)⸨X⸩ (residue O c) := by
  have e : ∀ n, (ι (algebraMap F (regularOff_2 j) c.1)).coeff n = (HahnSeries.single 0 c.1).coeff n :=
    fun n => by rw [ι.commutes, aux_sym_7962.AuxNs3968.laurent_alg_hom_eq_lem_28]
  rw [aux_sym_7962.AuxNs3968.laurent_alg_hom_eq_lem_28]
  ext n
  rw [local_ring_coeff_eq_lem_2]
  by_cases hn : n = 0
  · subst hn
    rw [HahnSeries.coeff_single_same]
    exact congrArg (residue O) (Subtype.ext (by
      show (ι (algebraMap F _ c.1)).coeff 0 = c.1
      rw [e, HahnSeries.coeff_single_same]))
  · rw [HahnSeries.coeff_single_of_ne hn]
    refine (congrArg (residue O) (Subtype.ext ?_)).trans (map_zero _)
    show (ι (algebraMap F _ c.1)).coeff n = 0
    rw [e, HahnSeries.coeff_single_of_ne hn]

def laurentSubalgebraDef_4 : Subalgebra (ResidueField O) (ResidueField O)⸨X⸩ where
  toSubsemiring := (aux_sym_27 hO hB).rangeS
  algebraMap_mem' c := by
    obtain ⟨c, rfl⟩ := residue_surjective c
    exact ⟨⟨_, (alg_hom_iff_lem_68 hB c.1).2 ((hO _).1 c.2)⟩, aux_sym_6228 hO hB c _⟩

def auxDef_8463 : IntermediateField (ResidueField O) (ResidueField O)⸨X⸩ :=
  IntermediateField.adjoin (ResidueField O) (Set.range (aux_sym_27 hO hB))

instance h_step_22534 : Algebra (ResidueField O) (auxDef_8463 hO hB) :=
  (auxDef_8463 hO hB).algebra

open Classical in
def laurentDef_11 (f : K) : (ResidueField O)⸨X⸩ :=
  if h : AuxNs1967 hO hB f then
    aux_sym_27 hO hB ⟨h.choose, h.choose_spec.choose_spec.choose⟩ /
      aux_sym_27 hO hB ⟨h.choose_spec.choose, h.choose_spec.choose_spec.choose_spec.choose⟩
  else 0

theorem aux_eq_lem_13113 {f : K} {b d : regularOff_2 j} (hb : b ∈ B) (hd : d ∈ B)
    (aux_sym_6653 : aux_sym_27 hO hB ⟨d, hd⟩ ≠ 0) (e : j f * d = b) :
    laurentDef_11 hO hB f = aux_sym_27 hO hB ⟨b, hb⟩ / aux_sym_27 hO hB ⟨d, hd⟩ := by
  have h : AuxNs1967 hO hB f := ⟨b, d, hb, hd, aux_sym_6653, e⟩
  rw [laurentDef_11, dif_pos h]
  obtain ⟨hb₁, hd₁, h_step_16544, e₁⟩ := h.choose_spec.choose_spec
  rw [div_eq_div_iff h_step_16544 aux_sym_6653, ← map_mul, ← map_mul]
  congr 1
  apply Subtype.ext
  change h.choose * d = b * h.choose_spec.choose
  apply Subtype.ext
  rw [MulMemClass.coe_mul, MulMemClass.coe_mul]
  linear_combination (-(d : F⸨X⸩)) * e₁ + ((h.choose_spec.choose : regularOff_2 j) : F⸨X⸩) * e

theorem aux_eq_lem_5624 {b d : regularOff_2 j} (hb : b ∈ B) (hd : d ∈ B) :
    aux_sym_27 hO hB ⟨b * d, B.mul_mem hb hd⟩ = aux_sym_27 hO hB ⟨b, hb⟩ * aux_sym_27 hO hB ⟨d, hd⟩ := by
  exact (aux_sym_27 hO hB).map_mul ⟨b, hb⟩ ⟨d, hd⟩

theorem aux_eq_lem_6354 {b d : regularOff_2 j} (hb : b ∈ B) (hd : d ∈ B) :
    aux_sym_27 hO hB ⟨b + d, B.add_mem hb hd⟩ = aux_sym_27 hO hB ⟨b, hb⟩ + aux_sym_27 hO hB ⟨d, hd⟩ := by
  exact (aux_sym_27 hO hB).map_add ⟨b, hb⟩ ⟨d, hd⟩

theorem aux_eq_zero_lem_1372 : aux_sym_27 hO hB ⟨0, B.zero_mem⟩ = 0 := map_zero _

theorem aux_eq_lem_1210 : aux_sym_27 hO hB ⟨1, B.one_mem⟩ = 1 := map_one _

variable [IsDiscreteValuationRing O] {ϖ : O}

def auxDef_3954 (hϖ : Irreducible ϖ) (hι : Function.Injective ι)
    (h_step_26873 : Submodule.span F (B : Set (regularOff_2 j)) = ⊤)
    (h_step_43002 : ∀ f : K, ∃ c : K, c ≠ 0 ∧ j c ∈ regularOff_2 j ∧ j (c * f) ∈ regularOff_2 j) :
    auxDef_2025 hO hB hϖ hι h_step_26873 h_step_43002 →+* auxDef_8463 hO hB where
  toFun f := ⟨laurentDef_11 hO hB f.1, by
    obtain ⟨b, d, hb, hd, aux_sym_6653, e⟩ := f.2
    rw [aux_eq_lem_13113 hO hB hb hd aux_sym_6653 e]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩)
      (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩)⟩
  map_one' := Subtype.ext (by
    change laurentDef_11 hO hB 1 = 1
    rw [aux_eq_lem_13113 hO hB B.one_mem B.one_mem (aux_ne_zero_lem_790 hO hB) (by simp), aux_eq_lem_1210, div_one])
  map_mul' f f' := Subtype.ext (by
    obtain ⟨b, d, hb, hd, aux_sym_6653, e⟩ := f.2
    obtain ⟨b', d', hb', hd', h_step_20583, e'⟩ := f'.2
    change laurentDef_11 hO hB (f.1 * f'.1) = laurentDef_11 hO hB f.1 * laurentDef_11 hO hB f'.1
    rw [aux_eq_lem_13113 hO hB hb hd aux_sym_6653 e, aux_eq_lem_13113 hO hB hb' hd' h_step_20583 e',
      aux_eq_lem_13113 hO hB (B.mul_mem hb hb') (B.mul_mem hd hd') (aux_ne_zero_lem_612 hO hB hd hd' aux_sym_6653 h_step_20583)
        (by rw [map_mul, MulMemClass.coe_mul, MulMemClass.coe_mul, ← e, ← e']; ring),
      aux_eq_lem_5624 hO hB hb hb', aux_eq_lem_5624 hO hB hd hd', div_mul_div_comm])
  map_zero' := Subtype.ext (by
    change laurentDef_11 hO hB 0 = 0
    rw [aux_eq_lem_13113 hO hB B.zero_mem B.one_mem (aux_ne_zero_lem_790 hO hB) (by simp), aux_eq_zero_lem_1372, zero_div])
  map_add' f f' := Subtype.ext (by
    obtain ⟨b, d, hb, hd, aux_sym_6653, e⟩ := f.2
    obtain ⟨b', d', hb', hd', h_step_20583, e'⟩ := f'.2
    change laurentDef_11 hO hB (f.1 + f'.1) = laurentDef_11 hO hB f.1 + laurentDef_11 hO hB f'.1
    rw [aux_eq_lem_13113 hO hB hb hd aux_sym_6653 e, aux_eq_lem_13113 hO hB hb' hd' h_step_20583 e',
      aux_eq_lem_13113 hO hB (B.add_mem (B.mul_mem hb hd') (B.mul_mem hb' hd)) (B.mul_mem hd hd')
        (aux_ne_zero_lem_612 hO hB hd hd' aux_sym_6653 h_step_20583)
        (by rw [map_add, AddMemClass.coe_add, MulMemClass.coe_mul, MulMemClass.coe_mul,
          MulMemClass.coe_mul, ← e, ← e']; ring),
      aux_eq_lem_6354 hO hB (B.mul_mem hb hd') (B.mul_mem hb' hd), aux_eq_lem_5624 hO hB hb hd',
      aux_eq_lem_5624 hO hB hb' hd, aux_eq_lem_5624 hO hB hd hd', div_add_div _ _ aux_sym_6653 h_step_20583,
      mul_comm (aux_sym_27 hO hB ⟨d, hd⟩) (aux_sym_27 hO hB ⟨b', hb'⟩)])

omit [IsDiscreteValuationRing O] in
include hO hB in
theorem iff_of_laurent_lem_3 (x : (ResidueField O)⸨X⸩) : x ∈ auxDef_8463 hO hB ↔
    ∃ b d : B, aux_sym_27 hO hB d ≠ 0 ∧ x = aux_sym_27 hO hB b / aux_sym_27 hO hB d ∨ x = 0 := by
  constructor
  · intro hx
    obtain ⟨r, hr, s, hs, e⟩ := IntermediateField.mem_adjoin_iff_div.1 hx
    have le : Algebra.adjoin (ResidueField O) (Set.range (aux_sym_27 hO hB)) ≤ laurentSubalgebraDef_4 hO hB :=
      Algebra.adjoin_le fun _ h => h
    obtain ⟨b, rfl⟩ := le hr
    obtain ⟨d, rfl⟩ := le hs
    by_cases hd : aux_sym_27 hO hB d = 0
    · exact ⟨b, d, Or.inr (by rw [e, hd, div_zero])⟩
    · exact ⟨b, d, Or.inl ⟨hd, e⟩⟩
  · rintro ⟨b, d, (⟨-, rfl⟩ | rfl)⟩
    · exact div_mem (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩)
        (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩)
    · exact zero_mem _

omit [IsDiscreteValuationRing O] in
include hO hB in
theorem coeff_eq_lem_141 {b : B} (h1 : (ι b.1).leadingCoeff = 1) :
    (aux_sym_27 hO hB b).order = (ι b.1).order ∧ (aux_sym_27 hO hB b).coeff (ι b.1).order = 1 := by
  have c1 : (aux_sym_27 hO hB b).coeff (ι b.1).order = 1 := by
    rw [local_ring_coeff_eq_lem_2]
    have : (⟨(ι b.1).coeff (ι b.1).order, (hO _).2 ((hB b.1).1 b.2 _)⟩ : O) = 1 :=
      Subtype.ext (by rw [HahnSeries.leadingCoeff_eq] at h1; exact h1)
    rw [this, map_one]
  refine ⟨le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (by rw [c1]; exact one_ne_zero)) ?_, c1⟩
  have aux_sym_6612 : aux_sym_27 hO hB b ≠ 0 := fun e => by
    rw [e, HahnSeries.coeff_zero] at c1; exact zero_ne_one c1
  apply HahnSeries.order_le_of_coeff_ne_zero
  intro e
  have := mt HahnSeries.coeff_order_eq_zero.1 aux_sym_6612
  rw [local_ring_coeff_eq_lem_2] at this
  apply this
  have : (⟨(ι b.1).coeff (aux_sym_27 hO hB b).order, (hO _).2 ((hB b.1).1 b.2 _)⟩ : O) = 0 :=
    Subtype.ext e
  rw [this, map_zero]

variable (hϖ : Irreducible ϖ) (hι : Function.Injective ι)
  (h_step_26873 : Submodule.span F (B : Set (regularOff_2 j)) = ⊤)
  (h_step_43002 : ∀ f : K, ∃ c : K, c ≠ 0 ∧ j c ∈ regularOff_2 j ∧ j (c * f) ∈ regularOff_2 j)

include hϖ hι h_step_26873 h_step_43002 in
theorem aux_lem_17661 {f : K} {a : regularOff_2 j} (ha : a ∈ B) (e : j f = a)
    (hf : f ∈ auxDef_2025 hO hB hϖ hι h_step_26873 h_step_43002) :
    ((auxDef_3954 hO hB hϖ hι h_step_26873 h_step_43002 ⟨f, hf⟩ : auxDef_8463 hO hB) : (ResidueField O)⸨X⸩) =
      aux_sym_27 hO hB ⟨a, ha⟩ := by
  change laurentDef_11 hO hB f = _
  rw [aux_eq_lem_13113 hO hB ha B.one_mem (aux_ne_zero_lem_790 hO hB) (by simp [e]), aux_eq_lem_1210, div_one]

include hϖ hι h_step_26873 h_step_43002 in
theorem aux_surjective_lem_28 (hreg : ∀ y : regularOff_2 j, ∃ f : K, j f = y) :
    Function.Surjective (auxDef_3954 hO hB hϖ hι h_step_26873 h_step_43002) := by
  rintro ⟨x, hx⟩
  obtain ⟨b, d, h | rfl⟩ := (iff_of_laurent_lem_3 hO hB x).1 hx
  · obtain ⟨aux_sym_6653, rfl⟩ := h
    obtain ⟨fb, aux_sym_8738⟩ := hreg b.1
    obtain ⟨fd, aux_sym_7311⟩ := hreg d.1
    have d0 : (d.1 : F⸨X⸩) ≠ 0 := fun e0 => aux_sym_6653 (by
      have : d = 0 := Subtype.ext (Subtype.ext e0)
      rw [this, map_zero])
    have e : j (fb / fd) * d.1 = b.1 := by
      rw [map_div₀, aux_sym_8738, aux_sym_7311, div_mul_cancel₀ _ d0]
    have hf : fb / fd ∈ auxDef_2025 hO hB hϖ hι h_step_26873 h_step_43002 := ⟨b.1, d.1, b.2, d.2, aux_sym_6653, e⟩
    refine ⟨⟨_, hf⟩, Subtype.ext ?_⟩
    change laurentDef_11 hO hB (fb / fd) = _
    rw [aux_eq_lem_13113 hO hB b.2 d.2 aux_sym_6653 e]
  · exact ⟨0, Subtype.ext (by rw [map_zero]; rfl)⟩

include hϖ hι h_step_26873 h_step_43002 in
theorem alg_hom_mem_lem_43 :
    auxDef_3954 hO hB hϖ hι h_step_26873 h_step_43002 '' {f | f.1 ∈ (algebraMap F K).range} =
      (algebraMap (ResidueField O) (auxDef_8463 hO hB)).range := by
  ext x
  constructor
  · rintro ⟨⟨f, hf⟩, ⟨c, rfl⟩, rfl⟩
    have hc : w c ≤ 1 := (alg_hom_iff_of_submodule_lem hO hB hϖ hι h_step_26873 h_step_43002 c).1 hf
    refine ⟨residue O ⟨c, (hO c).2 hc⟩, Subtype.ext ?_⟩
    rw [aux_lem_17661 hO hB hϖ hι h_step_26873 h_step_43002 ((alg_hom_iff_lem_68 hB c).2 hc) (j.commutes c) hf,
      aux_sym_6228 hO hB ⟨c, (hO c).2 hc⟩]
    rfl
  · rintro ⟨r, rfl⟩
    obtain ⟨c, rfl⟩ := residue_surjective r
    have hc : w c.1 ≤ 1 := (hO _).1 c.2
    have hf := (alg_hom_iff_of_submodule_lem hO hB hϖ hι h_step_26873 h_step_43002 c.1).2 hc
    refine ⟨⟨_, hf⟩, ⟨c.1, rfl⟩, Subtype.ext ?_⟩
    rw [aux_lem_17661 hO hB hϖ hι h_step_26873 h_step_43002 ((alg_hom_iff_lem_68 hB c.1).2 hc) (j.commutes _) hf,
      aux_sym_6228 hO hB c]
    rfl

omit [IsDiscreteValuationRing O] in
include hO hB in
theorem aux_lem_24134 :
    Field.AuxNs1082.AuxNs5502 (auxDef_8463 hO hB).val (laurentSubalgebraDef_4 hO hB) := by
  refine ⟨fun y hy => ⟨⟨y, IntermediateField.subset_adjoin _ _ hy⟩, rfl⟩, fun f => ?_⟩
  obtain ⟨b, d, h | h⟩ := (iff_of_laurent_lem_3 hO hB f.1).1 f.2
  · obtain ⟨aux_sym_6653, e⟩ := h
    refine ⟨aux_sym_27 hO hB d, ⟨d, rfl⟩, aux_sym_6653, ?_⟩
    change aux_sym_27 hO hB d * f.1 ∈ laurentSubalgebraDef_4 hO hB
    rw [e, mul_div_cancel₀ _ aux_sym_6653]
    exact ⟨b, rfl⟩
  · refine ⟨1, (laurentSubalgebraDef_4 hO hB).one_mem, one_ne_zero, ?_⟩
    change 1 * f.1 ∈ laurentSubalgebraDef_4 hO hB
    rw [h, mul_zero]
    exact (laurentSubalgebraDef_4 hO hB).zero_mem

end

section
open IsLocalRing

set_option maxHeartbeats 800000 in
theorem iff_of_number_field_submodule_lem [NumberField F] (before : AuxStruct230) (single : finrankDef_72)
    {O : ValuationSubring F}
    {B : Subalgebra O.toSubring (regularOff_2 j)} (hO : ∀ a, a ∈ O ↔ w a ≤ 1)
    (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) [IsDiscreteValuationRing O]
    [Finite (ResidueField O)] (hg : 0 < g) (hgen : auxDef_11259 F K g) (ht : ∃ t, (j t).order = 1)
    (h : AuxNs2932 g w ι μ) (h_step_26873 : Submodule.span F (B : Set (regularOff_2 j)) = ⊤)
    (aux_sym_7455 : AuxNs5246.AuxNs923 g (laurentSubalgebraDef_4 hO hB)) (normal : IsIntegrallyClosed (laurentSubalgebraDef_4 hO hB)) :
    ∃ (V : ValuationSubring K) (φ : V), laurentAlgHomDef_3 g w j φ ∧
      ∀ f (a : regularOff_2 j), j f = a.1 → (a ∈ B ↔ f ∈ V) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have pl := before.aux_sym_2113 F K g j hgen ht
  have gp := before.aux_sym_7455 F K g j hgen ht
  have hreg : ∀ y : regularOff_2 j, ∃ f : K, j f = y := fun y => by
    obtain ⟨f, -, e⟩ := (pl.1 y).1 y.2
    exact ⟨f, e⟩
  have h_step_43002 : ∀ f : K, ∃ c : K, c ≠ 0 ∧ j c ∈ regularOff_2 j ∧ j (c * f) ∈ regularOff_2 j :=
    fun f => by
    obtain ⟨c, c0, hc, hcf⟩ := gp.2.2 f
    exact ⟨c, c0, (pl.1 _).2 ⟨c, hc, rfl⟩, (pl.1 _).2 ⟨_, hcf, rfl⟩⟩
  have hι : Function.Injective ι := by
    intro x y e
    by_contra aux_sym_8036
    have z : ι (x - y) = 0 := by rw [map_sub, e, sub_self]
    have lead := (h.2.1 (x - y)).2
    rw [z, HahnSeries.leadingCoeff_zero] at lead
    have hxy : (x - y).1 ≠ 0 := fun e0 => aux_sym_8036 (sub_eq_zero.1 (Subtype.ext e0))
    exact mul_ne_zero (zpow_ne_zero _ h.1)
      ((map_ne_zero _).2 (HahnSeries.leadingCoeff_ne_zero.2 hxy)) lead.symm
  obtain ⟨a, ha, ord, lead⟩ := le_of_subalgebra_coeff_lem hg h B hB (2 * g) le_rfl
  obtain ⟨aux_sym_5027, hoff, h_step_14165⟩ := (pl.1 a.1).1 a.2
  have hφ : aux_sym_5027 ∈ auxDef_2025 hO hB hϖ hι h_step_26873 h_step_43002 :=
    (iff_of_submodule_lem_22 hO hB hϖ hι h_step_26873 h_step_43002 aux_sym_5027 a h_step_14165).1 ha
  have h_step_26564 : (j aux_sym_5027).order = -((2 * g : ℕ) : ℤ) := by
    rw [h_step_14165, ← (h.2.1 a).1, ord]
  refine ⟨auxDef_2025 hO hB hϖ hι h_step_26873 h_step_43002, ⟨aux_sym_5027, hφ⟩, ⟨?_, hoff, by rw [h_step_26564]; omega⟩,
    fun f a' e => iff_of_submodule_lem_22 hO hB hϖ hι h_step_26873 h_step_43002 f a' e⟩
  have R := before.fld_1973 (ResidueField O) (auxDef_8463 hO hB) g (auxDef_8463 hO hB).val
    (laurentSubalgebraDef_4 hO hB) aux_sym_7455 normal (aux_lem_24134 hO hB)
  have h_step_54755 := aux_lem_17661 hO hB hϖ hι h_step_26873 h_step_43002 ha h_step_14165 hφ
  have h_step_9946 : ((auxDef_8463 hO hB).val (auxDef_3954 hO hB hϖ hι h_step_26873 h_step_43002 ⟨aux_sym_5027, hφ⟩)).order =
      -((2 * g : ℕ) : ℤ) := by
    change ((auxDef_3954 hO hB hϖ hι h_step_26873 h_step_43002 ⟨aux_sym_5027, hφ⟩ : auxDef_8463 hO hB) :
      (ResidueField O)⸨X⸩).order = _
    rw [h_step_54755, (coeff_eq_lem_141 hO hB (b := ⟨a, ha⟩) lead).1, ord]
  have aux_sym_671 := before.aux_sym_2113 (ResidueField O) (auxDef_8463 hO hB) g (auxDef_8463 hO hB).val R.1 R.2.1
  have h_step_31934 : Field.laurentAlgHomDef_5 (auxDef_8463 hO hB).val (auxDef_3954 hO hB hϖ hι h_step_26873 h_step_43002 ⟨aux_sym_5027, hφ⟩) := by
    have mem : (auxDef_8463 hO hB).val (auxDef_3954 hO hB hϖ hι h_step_26873 h_step_43002 ⟨aux_sym_5027, hφ⟩) ∈
        regularOff_2 (auxDef_8463 hO hB).val := by
      rw [R.2.2]
      change ((auxDef_3954 hO hB hϖ hι h_step_26873 h_step_43002 ⟨aux_sym_5027, hφ⟩ : auxDef_8463 hO hB) :
        (ResidueField O)⸨X⸩) ∈ laurentSubalgebraDef_4 hO hB
      rw [h_step_54755]
      exact ⟨_, rfl⟩
    obtain ⟨f', hf', e'⟩ := (aux_sym_671.1 _).1 mem
    rwa [show f' = auxDef_3954 hO hB hϖ hι h_step_26873 h_step_43002 ⟨aux_sym_5027, hφ⟩ from Subtype.ext e'] at hf'
  have s1 := single F K g j hgen ht aux_sym_5027 (2 * g) hoff h_step_26564 (by omega)
  have s2 := single (ResidueField O) (auxDef_8463 hO hB) g (auxDef_8463 hO hB).val R.1 R.2.1 _ (2 * g)
    h_step_31934 h_step_9946 (by omega)
  refine ⟨ResidueField O, auxDef_8463 hO hB, inferInstance, inferInstance, inferInstance,
    auxDef_3954 hO hB hϖ hι h_step_26873 h_step_43002, fun c => alg_hom_iff_of_submodule_lem hO hB hϖ hι h_step_26873 h_step_43002 c,
    aux_surjective_lem_28 hO hB hϖ hι h_step_26873 h_step_43002 hreg, alg_hom_mem_lem_43 hO hB hϖ hι h_step_26873 h_step_43002, R.1,
    ?_, s2.2.1.trans s1.2.1.symm⟩
  rintro ⟨c, hc⟩
  have e1 := congrArg (fun x : auxDef_8463 hO hB => (x : (ResidueField O)⸨X⸩).order) hc
  rw [h_step_54755, (coeff_eq_lem_141 hO hB (b := ⟨a, ha⟩) lead).1, ord] at e1
  change (algebraMap (ResidueField O) (ResidueField O)⸨X⸩ c).order = _ at e1
  rw [aux_sym_7962.AuxNs3968.laurent_alg_hom_eq_lem_28] at e1
  by_cases c0 : c = 0
  · rw [c0, HahnSeries.single_eq_zero, HahnSeries.order_zero] at e1
    omega
  · rw [HahnSeries.order_single c0] at e1
    omega

end

section
open IsLocalRing AuxNs3968

set_option maxHeartbeats 800000 in
theorem aux_lem_32638 [NumberField F] (before : AuxStruct230) {O : ValuationSubring F}
    {B : Subalgebra O.toSubring (regularOff_2 j)} (hO : ∀ a, a ∈ O ↔ w a ≤ 1)
    (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) [IsDiscreteValuationRing O] (hg : 0 < g)
    (hgen : auxDef_11259 F K g) (ht : ∃ t, (j t).order = 1) (h : AuxNs2932 g w ι μ)
    (h_step_26873 : Submodule.span F (B : Set (regularOff_2 j)) = ⊤) :
    ∃ D : AuxStruct209 O.toSubring g, D.AuxNs91 ∧ (D.map (algebraMap O.toSubring F)).ring = ι.range := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have gp := before.aux_sym_7455 F K g j hgen ht
  have hA : AuxNs5246.AuxNs923 g ι.range := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      change (ι x).order ≤ 0
      rw [(h.2.1 x).1]
      exact gp.1.1 x.1 x.2
    · have : {k : ℕ | ∀ f ∈ ι.range, f.order ≠ -(k : ℤ)} =
          {k : ℕ | ∀ f ∈ regularOff_2 j, f.order ≠ -(k : ℤ)} := by
        ext k
        constructor
        · intro H f hf
          have := H (ι ⟨f, hf⟩) ⟨_, rfl⟩
          rwa [(h.2.1 _).1] at this
        · rintro H _ ⟨x, rfl⟩
          change (ι x).order ≠ _
          rw [(h.2.1 x).1]
          exact H x.1 x.2
      rw [this]
      exact gp.1.2
  obtain ⟨C, hC, -, h_step_2826⟩ := (before.cells.aux_sym_10313.aux_sym_9094 F g ι.range).1 hA.1 hA.2
  have : IsFractionRing O.toSubring F := (inferInstance : IsFractionRing O F)
  have : IsDiscreteValuationRing O.toSubring := (inferInstance : IsDiscreteValuationRing O)
  obtain ⟨D, hD, h_step_21353, -⟩ := before.cells.model O.toSubring F g C hg hC (fun k hk => by
      obtain ⟨a, ord, lead, int⟩ := aux_decl_332 h hk
      refine ⟨ι a, h_step_2826 ▸ ⟨a, rfl⟩, ⟨?_, fun n hn => ?_⟩, fun n => ⟨⟨_, (hO _).2 (int n)⟩, rfl⟩⟩
      · rw [← ord, ← HahnSeries.leadingCoeff_eq, lead]
      · exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [ord]; exact hn))
    (fun k _ => by
      obtain ⟨x, hx⟩ : C.f k ∈ ι.range := h_step_2826 ▸ Algebra.subset_adjoin ⟨k, rfl⟩
      obtain ⟨m, hm⟩ := aux_lem_19711 hO hB hϖ h_step_26873 x
      refine ⟨ϖ.1 ^ m, pow_ne_zero _ fun e => hϖ.ne_zero (Subtype.ext e), fun n => ?_⟩
      have := (hB _).1 hm n
      rw [aux_eq_lem_17] at this
      refine ⟨⟨_, (hO _).2 ?_⟩, rfl⟩
      rw [← hx]
      exact this)
  exact ⟨D, hD, h_step_21353.trans h_step_2826⟩

end

section
open IsLocalRing AuxNs3968
variable {O : ValuationSubring F} {B : Subalgebra O.toSubring (regularOff_2 j)}
  (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1)

omit [Algebra F K] in
theorem coeff_eq_of_laurent_ring_hom_lem_7 {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) (y : R⸨X⸩) (n : ℤ) :
    (ringHomDef_94 ρ y).coeff n = ρ (y.coeff n) := rfl

omit [Algebra F K] in
theorem eq_of_laurent_ring_hom_lem_12 {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) (c : R) (y : R⸨X⸩) :
    ringHomDef_94 ρ (c • y) = ρ c • ringHomDef_94 ρ y := by
  ext n
  rw [coeff_eq_of_laurent_ring_hom_lem_7, HahnSeries.coeff_smul, HahnSeries.coeff_smul, coeff_eq_of_laurent_ring_hom_lem_7, smul_eq_mul,
    smul_eq_mul, map_mul]

omit [Algebra F K] in
theorem coeff_ne_zero_of_laurent_lem_6 {R : Type} [CommRing R] (y : R⸨X⸩) :
    {l : ℕ | y.coeff (-(l : ℤ)) ≠ 0}.Finite := by
  refine (Set.finite_Iic (-y.order).toNat).subset fun l hl => ?_
  have := HahnSeries.order_le_of_coeff_ne_zero hl
  simp only [Set.mem_Iic]
  omega

set_option maxHeartbeats 800000 in
include hO hB in
theorem iff_of_laurent_alg_hom_lem_11 (before : AuxStruct230) {D : AuxStruct209 O.toSubring g}
    (hD : D.AuxNs91) (h_step_21353 : (D.map (algebraMap O.toSubring F)).ring = ι.range) (y : O⸨X⸩) :
    y ∈ D.ring ↔ ∃ b : B, lift hO hB b = y := by
  have aux_sym_3452 := before.cells.aux_sym_10313.aux_sym_9134 O.toSubring g D hD
  have aux_sym_2756 := aux_sym_3452.2.2.2.2.2.1 F (algebraMap O.toSubring F)
  have bl' := before.cells.aux_sym_10313.aux_sym_9134 F g _ aux_sym_2756.1
  constructor
  · intro hy
    have hm : ringHomDef_94 (algebraMap O.toSubring F) y ∈ ι.range := h_step_21353 ▸ aux_sym_2756.2.2.2.1 y hy
    obtain ⟨x, hx⟩ := hm
    have hxB : x ∈ B := (hB x).2 fun n => by
      have e : (ι x).coeff n = (y.coeff n).1 := congrArg (fun z => HahnSeries.coeff z n) hx
      rw [e]
      exact (hO _).1 (y.coeff n).2
    refine ⟨⟨x, hxB⟩, ?_⟩
    ext n
    exact congrArg (fun z => HahnSeries.coeff z n) hx
  · rintro ⟨b, rfl⟩
    rw [aux_sym_3452.1]
    apply injective_of_ring_hom_lem_11 (algebraMap O.toSubring F) (fun x y e => Subtype.ext e)
    have hfin : (Function.support fun l : ℕ => (lift hO hB b).coeff (-(l : ℤ)) • D.f l).Finite :=
      (coeff_ne_zero_of_laurent_lem_6 (lift hO hB b)).subset fun l hl h0 => hl (by
        show (lift hO hB b).coeff (-(l : ℤ)) • D.f l = 0
        rw [h0, zero_smul])
    rw [map_finsum _ hfin]
    have hι' : ι b.1 ∈ (D.map (algebraMap O.toSubring F)).ring := h_step_21353 ▸ ⟨b.1, rfl⟩
    change ringHomDef_94 O.subtype (lift hO hB b) = _
    rw [aux_eq_lem_14207, (bl'.1 _).1 hι']
    refine finsum_congr fun l => ?_
    rw [eq_of_laurent_ring_hom_lem_12]
    rfl

end

section
open IsLocalRing AuxNs3968

omit [Algebra F K] in
theorem iff_of_subalgebra_lem_3 {R L : Type} [CommRing R] [Field L] [Algebra R L]
    {S : Subalgebra R L} : IsIntegrallyClosed S ↔
      ∀ y : L, IsIntegral S y → (∃ a ∈ S, a ≠ 0 ∧ a * y ∈ S) → y ∈ S := by
  let i : FractionRing S →ₐ[S] L := IsFractionRing.liftAlgHom (g := Algebra.ofId S L)
    Subtype.val_injective
  have hi : Function.Injective i := i.toRingHom.injective
  rw [isIntegrallyClosed_iff (FractionRing S)]
  refine ⟨fun H y hy ⟨a, ha, ha0, hay⟩ => ?_, fun H z hz => ?_⟩
  · have e : i (algebraMap S _ ⟨_, hay⟩ / algebraMap S _ ⟨a, ha⟩) = y := by
      rw [map_div₀, i.commutes, i.commutes]
      exact mul_div_cancel_left₀ y ha0
    obtain ⟨c, hc⟩ := H ((isIntegral_algHom_iff i hi).1 (e ▸ hy))
    rw [← e, ← hc, i.commutes]
    exact c.2
  · obtain ⟨b, a, ha, rfl⟩ := IsFractionRing.div_surjective (A := S) z
    have ha0 : a.1 ≠ 0 := fun e => nonZeroDivisors.ne_zero ha (Subtype.ext e)
    refine ⟨⟨_, H _ (hz.map i) ⟨a, a.2, ha0, ?_⟩⟩, hi (i.commutes _)⟩
    rw [map_div₀, i.commutes, i.commutes]
    exact (mul_div_cancel₀ b.1 ha0).symm ▸ b.2

omit [Algebra F K] in
theorem of_ring_hom_lem_33 {k L : Type} [Field k] [Field L] (basis : aux_sym_7962.AuxNs3968.AuxNs4260)
    (ρ : k →+* L)
    {C : AuxStruct209 k g} (hC : C.AuxNs91) (h : IsIntegrallyClosed (C.map ρ).ring) :
    IsIntegrallyClosed C.ring := by
  obtain ⟨hC', -, -, mem, -⟩ := (basis k g C hC).2.2.2.2.2.1 L ρ
  refine iff_of_subalgebra_lem_3.2 fun y hy ⟨a, ha, ha0, hay⟩ => ?_
  let φ : C.ring →+* (C.map ρ).ring :=
    ((ringHomDef_94 ρ).comp C.ring.val.toRingHom).codRestrict _ fun z => mem _ z.2
  have h₁ : ringHomDef_94 ρ y ∈ (C.map ρ).ring := iff_of_subalgebra_lem_3.1 h _
    (hy.map_of_comp_eq φ (ringHomDef_94 ρ) (RingHom.ext fun _ => rfl))
    ⟨ringHomDef_94 ρ a, mem a ha, (map_ne_zero _).2 ha0, by rw [← map_mul]; exact mem _ hay⟩
  rw [(basis k g C hC).1]
  refine (ringHomDef_94 ρ).injective ((((basis L g _ hC').1 _).1 h₁).trans (Eq.symm ?_))
  refine ((ringHomDef_94 ρ).toAddMonoidHom.map_finsum_of_preimage_zero
    (fun x hx => (map_eq_zero (ringHomDef_94 ρ)).1 hx) _).trans (finsum_congr fun l => ?_)
  ext n
  exact map_mul ρ (y.coeff _) ((C.f l).coeff n)

end

section
open IsLocalRing AuxNs3968
variable {O : ValuationSubring F} {B : Subalgebra O.toSubring (regularOff_2 j)}
  (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1)

theorem aux_injective_lem_111 (h : AuxNs2932 g w ι μ) : Function.Injective ι := by
  intro x y e
  by_contra aux_sym_8036
  have z : ι (x - y) = 0 := by rw [map_sub, e, sub_self]
  have lead := (h.2.1 (x - y)).2
  rw [z, HahnSeries.leadingCoeff_zero] at lead
  have hxy : (x - y).1 ≠ 0 := fun e0 => aux_sym_8036 (sub_eq_zero.1 (Subtype.ext e0))
  exact mul_ne_zero (zpow_ne_zero _ h.1)
    ((map_ne_zero _).2 (HahnSeries.leadingCoeff_ne_zero.2 hxy)) lead.symm

include hO hB in
theorem alg_hom_eq_lem_6 (r : O.toSubring) :
    lift hO hB (algebraMap O.toSubring B r) = algebraMap O.toSubring (O.toSubring)⸨X⸩ r := by
  apply injective_of_ring_hom_lem_11 O.subtype Subtype.val_injective
  rw [aux_eq_lem_14207]
  change ι (algebraMap F (regularOff_2 j) r.1) = _
  rw [ι.commutes, aux_sym_7962.AuxNs3968.laurent_alg_hom_eq_lem_28, aux_sym_7962.AuxNs3968.laurent_alg_hom_eq_lem_28]
  ext n
  rw [coeff_eq_of_laurent_ring_hom_lem_7]
  by_cases hn : n = 0
  · subst hn
    rw [HahnSeries.coeff_single_same, HahnSeries.coeff_single_same]
    rfl
  · rw [HahnSeries.coeff_single_of_ne hn, HahnSeries.coeff_single_of_ne hn, map_zero]

set_option maxHeartbeats 800000 in
include hO hB in
theorem aux_lem_29120 (before : AuxStruct230) (hι : Function.Injective ι) {D : AuxStruct209 O.toSubring g}
    (hD : D.AuxNs91) (h_step_21353 : (D.map (algebraMap O.toSubring F)).ring = ι.range) :
    Nonempty (B ≃ₐ[O.toSubring] D.ring) := by
  have mem : ∀ b : B, lift hO hB b ∈ D.ring := fun b =>
    (iff_of_laurent_alg_hom_lem_11 hO hB before hD h_step_21353 _).2 ⟨b, rfl⟩
  let f : B →ₐ[O.toSubring] D.ring :=
    { toFun := fun b => ⟨lift hO hB b, mem b⟩
      map_one' := Subtype.ext ((ring_hom_aux hO hB).map_one)
      map_mul' := fun a b => Subtype.ext ((ring_hom_aux hO hB).map_mul a b)
      map_zero' := Subtype.ext ((ring_hom_aux hO hB).map_zero)
      map_add' := fun a b => Subtype.ext ((ring_hom_aux hO hB).map_add a b)
      commutes' := fun r => Subtype.ext (alg_hom_eq_lem_6 hO hB r) }
  refine ⟨AlgEquiv.ofBijective f ⟨fun a b e => ?_, fun y => ?_⟩⟩
  · have e' : lift hO hB a = lift hO hB b := congrArg Subtype.val e
    have e'' := congrArg (ringHomDef_94 O.subtype) e'
    rw [aux_eq_lem_14207, aux_eq_lem_14207] at e''
    exact Subtype.ext (hι e'')
  · obtain ⟨b, hb⟩ := (iff_of_laurent_alg_hom_lem_11 hO hB before hD h_step_21353 y.1).1 y.2
    exact ⟨b, Subtype.ext hb⟩

end

section
open IsLocalRing AuxNs3968

set_option maxHeartbeats 800000 in
theorem of_number_field_submodule_lem_2 [NumberField F] (before : AuxStruct230) {O : ValuationSubring F}
    {B : Subalgebra O.toSubring (regularOff_2 j)} (hO : ∀ a, a ∈ O ↔ w a ≤ 1)
    (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) [IsDiscreteValuationRing O] (hg : 0 < g)
    (hgen : auxDef_11259 F K g) (ht : ∃ t, (j t).order = 1) (h : AuxNs2932 g w ι μ)
    (h_step_26873 : Submodule.span F (B : Set (regularOff_2 j)) = ⊤) [Algebra.Smooth O.toSubring B] :
    AuxNs5246.AuxNs923 g (laurentSubalgebraDef_4 hO hB) ∧ IsIntegrallyClosed (laurentSubalgebraDef_4 hO hB) := by
  obtain ⟨D, hD, h_step_21353⟩ := aux_lem_32638 before hO hB hg hgen ht h h_step_26873
  have hι := aux_injective_lem_111 h
  have : IsLocalRing O.toSubring := (inferInstance : IsLocalRing O)
  obtain ⟨e⟩ := aux_lem_29120 hO hB before hι hD h_step_21353
  have aux_sym_10448 : Algebra.Smooth O.toSubring D.ring := Algebra.Smooth.of_equiv e
  have cot := (before.cells.aux_sym_3412 g).2 O.toSubring D hD aux_sym_10448
    (AlgebraicClosure (ResidueField O.toSubring))
    ((algebraMap _ (AlgebraicClosure (ResidueField O.toSubring))).comp (residue O.toSubring))
  have aux_sym_3452 := before.cells.aux_sym_10313.aux_sym_9134 O.toSubring g D hD
  have aux_sym_1028 := aux_sym_3452.2.2.2.2.2.1 (ResidueField O.toSubring) (residue O.toSubring)
  have h_step_8907 : IsIntegrallyClosed (D.map (residue O.toSubring)).ring :=
    of_ring_hom_lem_33 before.cells.aux_sym_10313.aux_sym_9134
      (algebraMap _ (AlgebraicClosure (ResidueField O.toSubring))) aux_sym_1028.1 cot
  have h_step_5561 := (before.cells.aux_sym_10313.aux_sym_9094 (ResidueField O.toSubring) g
    (D.map (residue O.toSubring)).ring).2 _ aux_sym_1028.1 rfl
  have eq : ((laurentSubalgebraDef_4 hO hB : Subalgebra (ResidueField O) (ResidueField O)⸨X⸩) :
      Set (ResidueField O)⸨X⸩) = ((D.map (residue O.toSubring)).ring : Set _) := by
    ext x
    constructor
    · rintro ⟨b, rfl⟩
      exact aux_sym_1028.2.2.2.1 (lift hO hB b) ((iff_of_laurent_alg_hom_lem_11 hO hB before hD h_step_21353 _).2 ⟨b, rfl⟩)
    · intro hx
      change x ∈ Algebra.adjoin _ _ at hx
      induction hx using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨l, rfl⟩ := hx
        obtain ⟨b, hb⟩ := (iff_of_laurent_alg_hom_lem_11 hO hB before hD h_step_21353 (D.f l)).1
          (Algebra.subset_adjoin ⟨l, rfl⟩)
        refine ⟨b, ?_⟩
        change ringHomDef_94 (residue O) (lift hO hB b) = _
        rw [hb]
        rfl
      | algebraMap r => exact (laurentSubalgebraDef_4 hO hB).algebraMap_mem r
      | add x y _ _ hx hy => exact (laurentSubalgebraDef_4 hO hB).add_mem hx hy
      | mul x y _ _ hx hy => exact (laurentSubalgebraDef_4 hO hB).mul_mem hx hy
  have aux_sym_4868 : laurentSubalgebraDef_4 hO hB = (D.map (residue O.toSubring)).ring := SetLike.coe_injective eq
  rw [aux_sym_4868]
  exact ⟨⟨h_step_5561.1, h_step_5561.2.1⟩, h_step_8907⟩

end

end AuxNs4778

theorem AuxNs4778 : auxDef_9588 := by
  intro before single F K _ _ _ _ g w O j hO hgen ht hg ι μ B h hB h_step_26873 aux_sym_4595
  obtain ⟨⟨aux_sym_7164, fin⟩, -⟩ := before.aux_sym_1798 F K w O ∅ g hO
  obtain ⟨aux_sym_7455, normal⟩ :=
    AuxNs4778.of_number_field_submodule_lem_2 (w := w.1) before hO hB hg hgen ht h h_step_26873
  exact AuxNs4778.iff_of_number_field_submodule_lem (w := w.1) before single hO hB hg hgen ht h h_step_26873 aux_sym_7455 normal

end aux_sym_5167.AuxNs2369
