import Proofs.Valuation.ValuationDerivationAlgHom4

noncomputable section

namespace aux_sym_5167.AuxNs1603

open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 aux_sym_5167.aux_sym_6426
open Equiv

namespace AuxNs3663

def AuxNs998 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : AuxStruct28 D z c)
    (a : PadicAlgCl p) (A B C : F → F) : Prop :=
  (∀ g, g = A g ^ 2 + (z - algebraMap _ F a) * B g ^ 2 + 2 * C g) ∧
  (∀ ρ, aux_sym_7570 c a ρ → AuxNs5072 (z - algebraMap _ F a) A B C (H.v a ρ)) ∧
  (AuxStruct101 c a → AuxNs5072 (z - algebraMap _ F a) A B C (H.u a)) ∧
  ∀ b g, AuxStruct101 c b → H.u b g ≤ 1 → H.u b (A g) ≤ 1 ∧ H.u b (B g) ≤ 1 ∧ H.u b (C g) ≤ 1

def aux_decl_456 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : AuxStruct20 l D)
    (s : A.I × PadicAlgCl p) : (F → F) × (F → F) × (F → F) :=
  if h : ∃ T : (F → F) × (F → F) × (F → F), AuxNs998 (A.H s.1).toAuxStruct28 s.2 T.1 T.2.1 T.2.2 then h.choose
  else (id, id, id)

def aux_sym_10444 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : AuxStruct20 l D)
    (s : A.I × PadicAlgCl p) : F → F :=
  lift (A.z s.1 - algebraMap _ F s.2) (aux_decl_456 A s).1 (aux_decl_456 A s).2.1 (aux_decl_456 A s).2.2 ((A.H s.1).δ s.2)

theorem of_derivation_prime_lem_2 (hS : AuxNs3808) {p : ℕ} [Fact p.Prime] (hp : p = 2) {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    (A : AuxStruct20 l D) (hA : A.AuxNs3805) (s : A.I × PadicAlgCl p) (hs : AuxStruct101 (A.c s.1) s.2 ∨ s.2 = 0) :
    AuxNs998 (A.H s.1).toAuxStruct28 s.2 (aux_decl_456 A s).1 (aux_decl_456 A s).2.1 (aux_decl_456 A s).2.2 := by
  have hex : ∃ T : (F → F) × (F → F) × (F → F), AuxNs998 (A.H s.1).toAuxStruct28 s.2 T.1 T.2.1 T.2.2 := by
    obtain ⟨η, Φ, he, h_step_34073, hpr⟩ := hA s.1
    obtain ⟨A', B', C', h⟩ := hS p F D hp (A.z s.1) (A.c s.1) η Φ (A.H s.1).toAuxStruct28 he h_step_34073 hpr s.2 hs
    exact ⟨(A', B', C'), h⟩
  unfold aux_decl_456
  rw [dif_pos hex]
  exact hex.choose_spec

theorem aux_eq_lem_8085 (r : ℝ) (s : ℤ) :
    aux_sym_6360 (((Multiplicative.ofAdd (toLex (r, s)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ) = r := by
  unfold aux_sym_6360
  rw [dite_eq_right WithZero.coe_ne_zero]
  simp

theorem aux_eq_lem_10619 (r : ℝ) (s : ℤ) :
    aux_sym_9748 (((Multiplicative.ofAdd (toLex (r, s)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ) = -s := by
  unfold aux_sym_9748
  rw [dite_eq_right WithZero.coe_ne_zero]
  simp

theorem aux_eq_lem_5183 (γ : Γ) (hγ : γ ≠ 0) :
    ∃ (r : ℝ) (s : ℤ), γ = (((Multiplicative.ofAdd (toLex (r, s)) :
      Multiplicative (ℝ ×ₗ ℤ))) : Γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  exact ⟨(ofLex (Multiplicative.toAdd x)).1, (ofLex (Multiplicative.toAdd x)).2, by simp⟩

theorem aux_eq_lem_6023 :
    (1 : Γ) = (((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ))) : Γ) := by
  rfl

theorem aux_sym_5149 (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    aux_sym_6360 (γ * δ) = aux_sym_6360 γ + aux_sym_6360 δ ∧ aux_sym_9748 (γ * δ) = aux_sym_9748 γ + aux_sym_9748 δ ∧ aux_sym_6360 γ⁻¹ = -aux_sym_6360 γ ∧ aux_sym_9748 γ⁻¹ = -aux_sym_9748 γ ∧
    (γ ≤ δ ↔ aux_sym_6360 γ < aux_sym_6360 δ ∨ (aux_sym_6360 γ = aux_sym_6360 δ ∧ aux_sym_9748 δ ≤ aux_sym_9748 γ)) ∧
    (aux_sym_6360 γ = aux_sym_6360 δ → aux_sym_9748 γ = aux_sym_9748 δ → γ = δ) ∧ aux_sym_6360 1 = 0 ∧ aux_sym_9748 1 = 0 := by
  obtain ⟨a, m, rfl⟩ := aux_eq_lem_5183 γ hγ
  obtain ⟨b, n, rfl⟩ := aux_eq_lem_5183 δ hδ
  have hmul : ((((Multiplicative.ofAdd (toLex (a, m)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ) *
      (((Multiplicative.ofAdd (toLex (b, n)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ)) =
      (((Multiplicative.ofAdd (toLex (a + b, m + n)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ) := by
    rw [← WithZero.coe_mul, ← ofAdd_add]
    rfl
  have hinv : ((((Multiplicative.ofAdd (toLex (a, m)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ))⁻¹ =
      (((Multiplicative.ofAdd (toLex (-a, -m)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ) := by
    rw [← WithZero.coe_inv, ← ofAdd_neg]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmul, aux_eq_lem_8085, aux_eq_lem_8085, aux_eq_lem_8085]
  · rw [hmul, aux_eq_lem_10619, aux_eq_lem_10619, aux_eq_lem_10619]
    ring
  · rw [hinv, aux_eq_lem_8085, aux_eq_lem_8085]
  · rw [hinv, aux_eq_lem_10619, aux_eq_lem_10619]
  · rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.le_iff, aux_eq_lem_8085,
      aux_eq_lem_8085, aux_eq_lem_10619, aux_eq_lem_10619]
    simp only [ofLex_toLex, neg_le_neg_iff]
  · rw [aux_eq_lem_8085, aux_eq_lem_8085, aux_eq_lem_10619, aux_eq_lem_10619]
    intro h1 h2
    rw [h1, neg_inj.mp h2]
  · rw [aux_eq_lem_6023, aux_eq_lem_8085]
  · rw [aux_eq_lem_6023, aux_eq_lem_10619]
    simp

theorem le_of_derivation_lem_53 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 p K F D) (d : S.Dir) :
    (∀ x y, S.w d x ≤ S.w d y → S.aux_sym_6643 x ≤ S.aux_sym_6643 y) ∧ S.w d (p : F) < 1 := by
  refine ⟨fun x y hxy => ?_, ?_⟩
  · by_cases hx : x = 0
    · rw [hx, map_zero]
      exact zero_le
    by_cases hy : y = 0
    · rw [hy, map_zero] at hxy
      exact absurd ((S.w d).zero_iff.1 (le_antisymm hxy zero_le)) hx
    have hx0 : S.aux_sym_6643 x ≠ 0 := (S.aux_sym_6643).ne_zero_iff.2 hx
    have hy0 : S.aux_sym_6643 y ≠ 0 := (S.aux_sym_6643).ne_zero_iff.2 hy
    have hxd : S.w d x ≠ 0 := (S.w d).ne_zero_iff.2 hx
    have h_step_33282 : S.w d y ≠ 0 := (S.w d).ne_zero_iff.2 hy
    obtain ⟨-, -, -, -, hle, -, -, -⟩ := aux_sym_5149 _ _ hxd h_step_33282
    obtain ⟨-, -, -, -, h_step_35814, h_step_55077, -, -⟩ := aux_sym_5149 _ _ hx0 hy0
    rw [hle, S.size, S.size] at hxy
    rcases hxy with h | ⟨h, -⟩
    · exact h_step_35814.2 (Or.inl h)
    · exact (h_step_55077 h ((S.aux_sym_4058 x).trans (S.aux_sym_4058 y).symm)).le
  · by_cases hp : (p : F) = 0
    · rw [hp, map_zero]
      exact zero_lt_one
    have h0 : S.aux_sym_6643 (p : F) ≠ 0 := (S.aux_sym_6643).ne_zero_iff.2 hp
    have hd : S.w d (p : F) ≠ 0 := (S.w d).ne_zero_iff.2 hp
    obtain ⟨-, -, -, -, hle, -, h1, aux_sym_9003⟩ := aux_sym_5149 1 (S.aux_sym_6643 (p : F)) one_ne_zero h0
    have hlg : aux_sym_6360 (S.aux_sym_6643 (p : F)) < 0 := by
      by_contra hc
      rw [not_lt] at hc
      refine absurd S.small (not_lt.2 ?_)
      rw [hle, h1, aux_sym_9003, S.aux_sym_4058]
      rcases hc.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, le_rfl⟩
    obtain ⟨-, -, -, -, hle', -, h_step_48525, -⟩ := aux_sym_5149 1 (S.w d (p : F)) one_ne_zero hd
    refine lt_of_not_ge ?_
    rw [hle', h_step_48525, S.size]
    rintro (h | ⟨h, -⟩) <;> linarith

theorem nonempty_of_derivation_prime_lem_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : AuxStruct20 l D)
    {base : Set F} {T : A.I × PadicAlgCl p → Set F} (N : AuxNs160 A base T)
    (h : ∃ x, Nonempty (N.S x).Dir) (x : N.V) : Nonempty (N.S x).Dir := by
  exact ⟨N.up x⟩

theorem alg_hom_of_derivation_prime_lem {p : ℕ} [Fact p.Prime] (hp : p = 2) (hF : AuxNs67) {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} (S : aux_sym_348 2 (PadicAlgCl p) F D)
    (d : S.Dir) {z : F} {c a : PadicAlgCl p} (H : AuxStruct28 D z c) (A B C : F → F) (hd : AuxNs998 H a A B C)
    (hodd : Odd (aux_sym_9748 (S.w d (z - algebraMap _ F a))))
    (h_step_45986 : ∀ g h, (∀ ρ, aux_sym_7570 c a ρ → H.v a ρ g ≤ H.v a ρ h) → S.w d g ≤ S.w d h) :
    AuxStruct248 (S.w d) (S.δ d) (lift (z - algebraMap _ F a) A B C (S.δ d)) := by
  have h2 : S.w d (2 : F) < 1 := by
    have hB := (le_of_derivation_lem_53 S d).2
    simpa using hB
  refine hF (PadicAlgCl p) F (S.w d) (S.δ d) (z - algebraMap _ F a) A B C h2 (S.ap d) hodd hd.1 ?_
  intro g
  exact ⟨h_step_45986 _ _ fun ρ hρ => (hd.2.1 ρ hρ g).1, h_step_45986 _ _ fun ρ hρ => (hd.2.1 ρ hρ g).2.1,
    h_step_45986 _ _ fun ρ hρ => (hd.2.1 ρ hρ g).2.2⟩

theorem aux_iff_lem_310 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a ≤ b ↔ aux_sym_6360 a < aux_sym_6360 b ∨ (aux_sym_6360 a = aux_sym_6360 b ∧ aux_sym_9748 b ≤ aux_sym_9748 a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe,
    WithZero.coe_le_coe, neg_le_neg_iff]
  exact Prod.Lex.le_iff

theorem aux_eq_zero_lem_31 : aux_sym_6360 (1 : Γ) = 0 ∧ aux_sym_9748 (1 : Γ) = 0 := by
  constructor <;> simp [aux_sym_6360, aux_sym_9748] <;> rfl

theorem aux_le_lem_4250 {a : Γ} (h0 : aux_sym_6360 a = 0) (h1 : 0 ≤ aux_sym_9748 a) : a ≤ 1 := by
  by_cases ha : a = 0
  · simp [ha]
  · exact (aux_iff_lem_310 ha one_ne_zero).2
      (.inr ⟨by rw [h0, aux_eq_zero_lem_31.1], by rw [aux_eq_zero_lem_31.2]; exact h1⟩)

theorem aux_eq_lem_15081 {a : Γ} (ha : a ≠ 0) (h0 : aux_sym_6360 a = 0) (h1 : aux_sym_9748 a = 0) : a = 1 :=
  le_antisymm (aux_le_lem_4250 h0 h1.ge)
    ((aux_iff_lem_310 one_ne_zero ha).2 (.inr ⟨by rw [h0, aux_eq_zero_lem_31.1],
      by rw [aux_eq_zero_lem_31.2, h1]⟩))

theorem alg_hom_eq_of_valuation_lem_26 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : aux_sym_9762 K u) {c : K} (hc : c ≠ 0) : u (algebraMap K F c) = 1 :=
  aux_eq_lem_15081 ((Valuation.ne_zero_iff u).2 ((map_ne_zero (algebraMap K F)).2 hc))
    (hu.1 _) (hu.2 c)

theorem alg_hom_le_of_valuation_lem_5 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : aux_sym_9762 K u) (c : K) : u (algebraMap K F c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (alg_hom_eq_of_valuation_lem_26 hu hc).le


theorem alg_hom_of_derivation_prime_lem_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : AuxStruct20 l D)
    (hfl : aux_decl_37 D) (S : aux_sym_348 2 (PadicAlgCl p) F D) (d : S.Dir) (s : A.I × PadicAlgCl p)
    (A' B' C' : F → F) (hd : AuxNs998 (A.H s.1).toAuxStruct28 s.2 A' B' C') (hδ : S.δ d = (A.H s.1).δ s.2)
    (base : Set F) (h_step_31574 : A.auxDef_9895 base s (S.w d)) :
    subalgebraDef_14 S (lift (A.z s.1 - algebraMap _ F s.2) A' B' C' (S.δ d)) base d := by
  obtain ⟨P, hP, hw⟩ := h_step_31574
  have aux_sym_7039 : ∀ b ∈ P, aux_sym_9762 (PadicAlgCl p) ((A.H s.1).u b) :=
    fun b hb => ((A.H s.1).place b (hP b hb).1).1
  let R : Subalgebra (PadicAlgCl p) F :=
    { carrier := {g | ∀ b ∈ P, (A.H s.1).u b g ≤ 1}
      mul_mem' := fun {x y} hx hy b hb => by
        rw [map_mul]; exact mul_le_one' (hx b hb) (hy b hb)
      one_mem' := fun b _ => by simp
      add_mem' := fun {x y} hx hy b hb =>
        le_trans (Valuation.map_add _ _ _) (max_le (hx b hb) (hy b hb))
      zero_mem' := fun b _ => by simp
      algebraMap_mem' := fun c b hb => alg_hom_le_of_valuation_lem_5 (aux_sym_7039 b hb) c }
  have hR : ∀ g, g ∈ R ↔ ∀ b ∈ P, (A.H s.1).u b g ≤ 1 := fun g => Iff.rfl
  have h_step_50717 : ∀ x ∈ R, S.δ d x ∈ R := fun x hx b hb => by
    rw [hδ]; exact (A.H s.1).aux_sym_545 s.2 b x (hP b hb).1 (hx b hb)
  have h2 : (2 : F) = algebraMap (PadicAlgCl p) F 2 := (map_ofNat _ 2).symm
  have h_step_7402 : (2 : F) ∈ R := by rw [h2]; exact R.algebraMap_mem 2
  have h_step_26196 : (2 : F)⁻¹ ∈ R := fun b hb => by
    rw [map_inv₀, h2, alg_hom_eq_of_valuation_lem_26 (aux_sym_7039 b hb) two_ne_zero, inv_one]
  have h_step_41314 : A.z s.1 - algebraMap _ F s.2 ∈ R := fun b hb => by
    have he : A.z s.1 - algebraMap _ F s.2 =
        (A.z s.1 - algebraMap _ F b) + algebraMap _ F (b - s.2) := by rw [map_sub]; ring
    rw [he]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (alg_hom_le_of_valuation_lem_5 (aux_sym_7039 b hb) _))
    have hpb := (A.H s.1).place b (hP b hb).1
    exact aux_le_lem_4250 (hpb.1.1 _) (by rw [hpb.2]; exact zero_le_one)
  refine ⟨R, fun g hg => ⟨fun b hb => ?_, fun b hb => ?_⟩, fun g hg => ?_⟩
  · by_cases h0 : g = 0
    · simp [h0]
    · rw [aux_eq_lem_15081 ((Valuation.ne_zero_iff _).2 h0) ((aux_sym_7039 b hb).1 g) ((hP b hb).2 g hg)]
  · by_cases h0 : g = 0
    · simp [h0]
    · rw [map_inv₀,
        aux_eq_lem_15081 ((Valuation.ne_zero_iff _).2 h0) ((aux_sym_7039 b hb).1 g) ((hP b hb).2 g hg),
        inv_one]
  have hA : A' g ∈ R := fun b hb => (hd.2.2.2 b g (hP b hb).1 (hg b hb)).1
  have hB : B' g ∈ R := fun b hb => (hd.2.2.2 b g (hP b hb).1 (hg b hb)).2.1
  have hC : C' g ∈ R := fun b hb => (hd.2.2.2 b g (hP b hb).1 (hg b hb)).2.2
  refine ⟨fun b hb => hfl.reg _ (aux_sym_7039 b hb) g (hg b hb), h_step_50717 g hg, ?_, hw g hg⟩
  unfold lift
  rw [div_eq_mul_inv]
  refine add_mem (mul_mem (mul_mem (pow_mem hA 2) h_step_41314) (pow_mem hB 2))
    (pow_mem (sub_mem (sub_mem (mul_mem ?_ h_step_26196) hC) (h_step_50717 _ hC)) 2)
  refine sub_mem (sub_mem (sub_mem (h_step_50717 _ hg) ?_) ?_) ?_
  · exact mul_mem (mul_mem h_step_7402 hA) (h_step_50717 _ hA)
  · exact mul_mem (mul_mem (mul_mem h_step_7402 h_step_41314) hB) (h_step_50717 _ hB)
  · exact mul_mem (pow_mem hB 2) (h_step_50717 _ h_step_41314)

theorem iff_of_valuation_lem_15 {F : Type} [Field F] (u : Valuation F Γ) (hu : ∀ g, aux_sym_6360 (u g) = 0)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : u g ≤ u h ↔ aux_sym_9748 (u h) ≤ aux_sym_9748 (u g) := by
  have hg' : u g ≠ 0 := (Valuation.ne_zero_iff u).2 hg
  have hh' : u h ≠ 0 := (Valuation.ne_zero_iff u).2 hh
  rw [(aux_sym_5149 (u g) (u h) hg' hh').2.2.2.2.1, hu, hu]
  simp

theorem iff_of_valuation_lem {F : Type} [Field F] (u : Valuation F Γ) (hu : ∀ g, aux_sym_6360 (u g) = 0)
    {g : F} (hg : g ≠ 0) : u g ≤ 1 ↔ 0 ≤ aux_sym_9748 (u g) := by
  have h1 := iff_of_valuation_lem_15 u hu hg one_ne_zero
  rwa [map_one, (aux_sym_5149 1 1 one_ne_zero one_ne_zero).2.2.2.2.2.2.2] at h1

theorem aux_eq_lem_9216 {γ : Γ} (hγ : γ ≠ 0) (k : ℕ) : aux_sym_9748 (γ ^ k) = k * aux_sym_9748 γ := by
  induction k with
  | zero => simpa using (aux_sym_5149 1 1 one_ne_zero one_ne_zero).2.2.2.2.2.2.2
  | succ k ih =>
    rw [pow_succ, (aux_sym_5149 _ _ (pow_ne_zero _ hγ) hγ).2.1, ih]
    push_cast
    ring

theorem aux_eq_lem_6126 {γ : Γ} (hγ : γ ≠ 0) (n : ℤ) : aux_sym_9748 (γ ^ n) = n * aux_sym_9748 γ := by
  cases n with
  | ofNat k => simpa using aux_eq_lem_9216 hγ k
  | negSucc k =>
    rw [zpow_negSucc, (aux_sym_5149 _ _ (pow_ne_zero _ hγ) hγ).2.2.2.1, aux_eq_lem_9216 hγ]
    rw [Int.negSucc_eq]
    push_cast
    ring

theorem alg_hom_of_derivation_prime_lem_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : AuxStruct20 l D)
    (hfl : aux_decl_37 D) (S : aux_sym_348 2 (PadicAlgCl p) F D) (d : S.Dir) (s : A.I × PadicAlgCl p)
    (A' B' C' : F → F) (hd : AuxNs998 (A.H s.1).toAuxStruct28 s.2 A' B' C') (hδ : S.δ d = (A.H s.1).δ s.2)
    (aux_sym_6772 : Set F) (aux_sym_9899 : A.valuationDef_6 aux_sym_6772 s (S.w d)) :
    valuationDef_6 S (lift (A.z s.1 - algebraMap _ F s.2) A' B' C' (S.δ d)) aux_sym_6772 d
      ((A.H s.1).u s.2) := by
  have aux_sym_7472 : AuxStruct101 (A.c s.1) s.2 := aux_sym_9899.1
  obtain ⟨aux_sym_7039, hπ⟩ := (A.H s.1).place s.2 aux_sym_7472
  have hlg : ∀ g, aux_sym_6360 ((A.H s.1).u s.2 g) = 0 := aux_sym_7039.1
  have aux_sym_5293 : A.z s.1 - algebraMap (PadicAlgCl p) F s.2 ≠ 0 := by
    intro h
    rw [h, map_zero] at hπ
    simp [aux_sym_9748] at hπ
  have aux_sym_8036 : ∀ x : F, x ≠ 0 → (A.H s.1).u s.2 x ≠ 0 :=
    fun x hx => ((Valuation.ne_zero_iff _).2 hx)
  have h_step_13317 : (A.H s.1).u s.2 (A.z s.1 - algebraMap (PadicAlgCl p) F s.2) ≤ 1 :=
    (iff_of_valuation_lem _ hlg aux_sym_5293).2 (by rw [hπ]; norm_num)
  have h2 : (A.H s.1).u s.2 2 = 1 := by
    have h2K : (2 : PadicAlgCl p) ≠ 0 := two_ne_zero
    have h_step_15702 : (2 : F) = algebraMap (PadicAlgCl p) F 2 := (map_ofNat _ 2).symm
    have h_step_41701 : (2 : F) ≠ 0 := by
      rw [h_step_15702]
      exact (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).2 h2K
    have hA1 := aux_sym_5149 1 1 one_ne_zero one_ne_zero
    refine (aux_sym_5149 _ _ (aux_sym_8036 _ h_step_41701) one_ne_zero).2.2.2.2.2.1 ?_ ?_
    · rw [hlg, hA1.2.2.2.2.2.2.1]
    · rw [hA1.2.2.2.2.2.2.2, h_step_15702]
      exact aux_sym_7039.2 2
  unfold valuationDef_6
  refine ⟨aux_sym_7039, ⟨_, hπ⟩, ?_, ?_, ?_⟩
  · intro g h_step_5815
    have hg : g ≠ 0 := by
      rintro rfl
      exact h_step_5815 (map_zero D)
    have hreg : ∀ x, (A.H s.1).u s.2 x ≤ 1 → (A.H s.1).u s.2 (D x) ≤ 1 :=
      fun x hx => hfl.reg _ aux_sym_7039 x hx
    refine ⟨fun h0 => ?_, ?_⟩
    · exact (iff_of_valuation_lem _ hlg h_step_5815).1 (hreg g ((iff_of_valuation_lem _ hlg hg).2 h0))
    · set u := (A.H s.1).u s.2 with hu
      set π := A.z s.1 - algebraMap (PadicAlgCl p) F s.2 with h_step_19126
      set n := aux_sym_9748 (u g) with hn
      set e := g * π ^ (-n) with he
      have he0 : e ≠ 0 := mul_ne_zero hg (zpow_ne_zero _ aux_sym_5293)
      have aux_sym_681 : u π ≠ 0 := aux_sym_8036 _ aux_sym_5293
      have h_step_51180 : aux_sym_9748 (u e) = 0 := by
        rw [he, map_mul, (aux_sym_5149 _ _ (aux_sym_8036 _ hg) (aux_sym_8036 _ (zpow_ne_zero _ aux_sym_5293))).2.1, map_zpow₀,
          aux_eq_lem_6126 aux_sym_681, hπ, ← hn]
        ring
      have he1 : u e ≤ 1 := (iff_of_valuation_lem _ hlg he0).2 h_step_51180.ge
      have aux_sym_1561 : g = e * π ^ n := by
        rw [he, mul_assoc, ← zpow_add₀ aux_sym_5293, neg_add_cancel, zpow_zero, mul_one]
      have h_step_38221 : D g = D e * π ^ n + e * ((n : F) * (π ^ (n - 1) * D π)) := by
        conv_lhs => rw [aux_sym_1561]
        rw [Derivation.leibniz, Derivation.leibniz_zpow]
        simp only [smul_eq_mul, zsmul_eq_mul]
        ring
      have hn1 : u (n : F) ≤ 1 := by
        by_cases aux_sym_1930 : (n : F) = 0
        · rw [aux_sym_1930, map_zero]
          exact zero_le
        · refine (iff_of_valuation_lem _ hlg aux_sym_1930).2 ?_
          rw [← map_intCast (algebraMap (PadicAlgCl p) F) n]
          exact (aux_sym_7039.2 _).ge
      have h_step_21017 : u (D π) ≤ 1 := hreg π h_step_13317
      have hpn : π ^ n = π ^ (n - 1) * π := by
        rw [← zpow_add_one₀ aux_sym_5293, sub_add_cancel]
      have hb : u (D g) ≤ u (π ^ (n - 1)) := by
        rw [h_step_38221]
        apply Valuation.map_add_le
        · rw [Valuation.map_mul u (D e), hpn, Valuation.map_mul u (π ^ (n - 1))]
          calc u (D e) * (u (π ^ (n - 1)) * u π) ≤ u (π ^ (n - 1)) * u π :=
                mul_le_of_le_one_left' (hreg e he1)
            _ ≤ u (π ^ (n - 1)) := mul_le_of_le_one_right' h_step_13317
        · rw [Valuation.map_mul u e, Valuation.map_mul u (n : F), Valuation.map_mul u (π ^ (n - 1))]
          calc u e * (u (n : F) * (u (π ^ (n - 1)) * u (D π)))
              ≤ u (n : F) * (u (π ^ (n - 1)) * u (D π)) := mul_le_of_le_one_left' he1
            _ ≤ u (π ^ (n - 1)) * u (D π) := mul_le_of_le_one_left' hn1
            _ ≤ u (π ^ (n - 1)) := mul_le_of_le_one_right' h_step_21017
      have aux_sym_1338 := (iff_of_valuation_lem_15 _ hlg h_step_5815 (zpow_ne_zero _ aux_sym_5293)).1 hb
      rw [map_zpow₀, aux_eq_lem_6126 aux_sym_681, hπ] at aux_sym_1338
      linarith
  · intro g
    rw [hδ]
    have hc : ∀ x, (A.H s.1).u s.2 ((A.H s.1).δ s.2 x) ≤ (A.H s.1).u s.2 x :=
      fun x => ((A.H s.1).centre s.2 x aux_sym_7472).1
    refine ⟨hc g, ?_⟩
    have hP := hd.2.2.1 aux_sym_7472
    set u := (A.H s.1).u s.2 with hu
    set π := A.z s.1 - algebraMap (PadicAlgCl p) F s.2 with h_step_19126
    set δ := (A.H s.1).δ s.2 with h_step_52427
    have ha : u (A' g) ^ 2 ≤ u g := by simpa [map_pow] using (hP g).1
    have hb : u π * u (B' g) ^ 2 ≤ u g := by simpa [map_mul, map_pow] using (hP g).2.1
    have hcc : u (C' g) ≤ u g := (hP g).2.2
    have t1 : u (2 * A' g * δ (A' g)) ≤ u g := by
      rw [map_mul, map_mul, h2, one_mul]
      calc u (A' g) * u (δ (A' g)) ≤ u (A' g) * u (A' g) := mul_le_mul_right (hc _) _
        _ = u (A' g) ^ 2 := (sq _).symm
        _ ≤ u g := ha
    have t2 : u (2 * π * B' g * δ (B' g)) ≤ u g := by
      rw [map_mul, map_mul, map_mul, h2, one_mul]
      calc u π * u (B' g) * u (δ (B' g)) ≤ u π * u (B' g) * u (B' g) :=
            mul_le_mul_right (hc _) _
        _ = u π * u (B' g) ^ 2 := by rw [sq, mul_assoc]
        _ ≤ u g := hb
    have aux_sym_9222 : u (B' g ^ 2 * δ π) ≤ u g := by
      rw [map_mul, map_pow]
      calc u (B' g) ^ 2 * u (δ π) ≤ u (B' g) ^ 2 * u π := mul_le_mul_right (hc _) _
        _ = u π * u (B' g) ^ 2 := mul_comm _ _
        _ ≤ u g := hb
    have hX : u ((δ g - 2 * A' g * δ (A' g) - 2 * π * B' g * δ (B' g) - B' g ^ 2 * δ π) / 2
        - C' g - δ (C' g)) ≤ u g := by
      refine Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ hcc) ((hc _).trans hcc)
      rw [map_div₀, h2, div_one]
      exact Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_sub_le _ (hc g) t1) t2) aux_sym_9222
    unfold lift
    apply Valuation.map_add_le
    · rw [mul_assoc, map_mul, map_pow, sq (u g)]
      exact mul_le_mul' (by simpa [map_pow] using ha) (by simpa [map_mul, map_pow] using hb)
    · rw [map_pow]
      exact pow_le_pow_left' hX 2
  · intro g hg
    exact ⟨(aux_sym_9899.2 g hg).1, (aux_sym_9899.2 g hg).2.1⟩

theorem alg_hom_of_derivation_prime_lem_4 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : AuxStruct20 l D)
    (hfl : aux_decl_37 D) (S : aux_sym_348 2 (PadicAlgCl p) F D) (d : S.Dir) (s : A.I × PadicAlgCl p)
    (A' B' C' : F → F) (hd : AuxNs998 (A.H s.1).toAuxStruct28 s.2 A' B' C') (hδ : S.δ d = (A.H s.1).δ s.2)
    (aux_sym_6772 : Set F) (aux_sym_9899 : A.valuationDef_6 aux_sym_6772 s (S.w d)) :
    valuationDef_23 S (lift (A.z s.1 - algebraMap _ F s.2) A' B' C' (S.δ d)) aux_sym_6772 d :=
  ⟨_, alg_hom_of_derivation_prime_lem_2 A hfl S d s A' B' C' hd hδ aux_sym_6772 aux_sym_9899⟩

theorem eq_of_derivation_lem_472 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 p K F D) (d : S.Dir) (x y : F)
    (h : S.w d x = S.w d y) : S.aux_sym_6643 x = S.aux_sym_6643 y :=
  le_antisymm ((le_of_derivation_lem_53 S d).1 x y h.le) ((le_of_derivation_lem_53 S d).1 y x h.ge)

theorem alg_hom_of_derivation_prime_lem_5 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} (S : aux_sym_348 2 (PadicAlgCl p) F D) (d : S.Dir) {z : F}
    {c a : PadicAlgCl p} (H : AuxStruct28 D z c) (A B C : F → F) (hd : AuxNs998 H a A B C)
    (hodd : Odd (aux_sym_9748 (S.w d (z - algebraMap _ F a))))
    (h_step_45986 : ∀ g h, (∀ ρ, aux_sym_7570 c a ρ → H.v a ρ g ≤ H.v a ρ h) → S.w d g ≤ S.w d h) :
    auxDef_7003 S.aux_sym_6643 (z - algebraMap _ F a) := by
  set t := z - algebraMap _ F a with ht
  have hB := (le_of_derivation_lem_53 S d).1
  have aux_sym_4616 : aux_sym_9748 (0 : Γ) = 0 := by simp [aux_sym_9748]
  have aux_sym_9449 : t ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero, aux_sym_4616] at hodd
    obtain ⟨k, hk⟩ := hodd
    omega
  have hwt : S.w d t ≠ 0 := (Valuation.ne_zero_iff _).2 aux_sym_9449
  refine ⟨aux_sym_9449, ?_, ?_⟩
  · intro x y
    by_cases hx : x = 0
    · subst hx; simp
    by_cases hy : y = 0
    · subst hy; simp
    have hwx : S.w d x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
    have hwy : S.w d y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
    have aux_sym_8036 : S.w d (x ^ 2) ≠ S.w d (t * y ^ 2) := by
      intro heq
      have h1 := congrArg aux_sym_9748 heq
      rw [Valuation.map_pow, Valuation.map_mul, Valuation.map_pow, pow_two, pow_two,
        (aux_sym_5149 _ _ hwx hwx).2.1, (aux_sym_5149 _ _ hwt (mul_ne_zero hwy hwy)).2.1,
        (aux_sym_5149 _ _ hwy hwy).2.1] at h1
      obtain ⟨k, hk⟩ := hodd
      omega
    have hsum := Valuation.map_add_of_distinct_val (S.w d) aux_sym_8036
    rw [← Valuation.map_pow, ← Valuation.map_pow, ← Valuation.map_mul]
    rcases le_total (S.w d (x ^ 2)) (S.w d (t * y ^ 2)) with h | h
    · rw [max_eq_right h] at hsum
      rw [max_eq_right (hB _ _ h)]
      exact eq_of_derivation_lem_472 S d _ _ hsum
    · rw [max_eq_left h] at hsum
      rw [max_eq_left (hB _ _ h)]
      exact eq_of_derivation_lem_472 S d _ _ hsum
  · intro g
    refine ⟨A g, B g, ?_⟩
    have h1 : g - A g ^ 2 - t * B g ^ 2 = 2 * C g := by
      have := hd.1 g
      linear_combination this
    rw [h1, ← Valuation.map_mul]
    apply hB
    rw [Valuation.map_mul, Valuation.map_mul]
    gcongr
    exact h_step_45986 _ _ fun ρ hρ => ((hd.2.1 ρ hρ) g).2.2

theorem alg_hom_le_of_valuation_derivation_lem_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c a : PadicAlgCl p} (H : AuxStruct28 D z c)
    (w : Valuation F Γ) (h_step_45986 : ∀ g h, (∀ ρ, aux_sym_7570 c a ρ → H.v a ρ g ≤ H.v a ρ h) → w g ≤ w h)
    (g : F) : w (D g * (z - algebraMap _ F a)) ≤ w (g * D (z - algebraMap _ F a)) := by
  have hD : D (z - algebraMap _ F a) = D z := by simp
  rw [hD]
  apply h_step_45986
  intro ρ hρ
  have h_step_22640 : algebraMap (PadicAlgCl p) F ρ ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]
    exact hρ.2.1
  have hg := H.aux_sym_3533 a ρ hρ Polynomial.X
  rw [Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton, Polynomial.coeff_X_one,
    map_one, map_one, map_div₀] at hg
  have aux_sym_6589 : H.v a ρ (z - algebraMap _ F a) = H.v a ρ (algebraMap _ F ρ) := by
    have aux_sym_8036 : H.v a ρ (algebraMap _ F ρ) ≠ 0 := by
      rw [ne_eq, Valuation.zero_iff]; exact h_step_22640
    rw [div_eq_one_iff_eq aux_sym_8036] at hg
    exact hg
  have hl := H.aux_sym_10973 a ρ hρ g
  rw [map_mul, map_mul, aux_sym_6589]
  rw [map_mul] at hl
  exact hl

theorem eq_of_derivation_lem_452 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (t : F) (hB : AuxNs1828 S t) (τ : S.Dir → F)
    (hlip : ∀ d g, S.w d (D g * τ d) ≤ S.w d (g * D (τ d))) (d : S.Dir) :
    S.aux_sym_6643 (D (τ d)) * S.aux_sym_6643 t = S.aux_sym_6643 (τ d) * S.aux_sym_6643 (D t) := by
  have h1 := hB.2 (τ d)
  have h2 := (le_of_derivation_lem_53 S d).1 _ _ (hlip d t)
  rw [map_mul] at h1
  rw [map_mul, map_mul] at h2
  apply le_antisymm h1
  rw [mul_comm (S.aux_sym_6643 (τ d)), mul_comm (S.aux_sym_6643 (D (τ d)))]
  exact h2

theorem ne_zero_of_derivation_lem_28 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (t : F) (hB : AuxNs1828 S t) (h_step_21322 : D t ≠ 0) (τ : S.Dir → F)
    (hτ : ∀ d, τ d ≠ 0 ∧ D (τ d) ≠ 0) (hlip : ∀ d g, S.w d (D g * τ d) ≤ S.w d (g * D (τ d)))
    (g : F) (hg : g ≠ 0) (heq : S.aux_sym_6643 (D g * t) = S.aux_sym_6643 g * S.aux_sym_6643 (D t)) (d : S.Dir) :
    D g ≠ 0 ∧
      aux_sym_9748 (S.w d g) + aux_sym_9748 (S.w d (D (τ d))) ≤ aux_sym_9748 (S.w d (D g)) + aux_sym_9748 (S.w d (τ d)) := by
  have ht : t ≠ 0 := by
    rintro rfl
    exact h_step_21322 (map_zero D)
  have h_step_5815 : D g ≠ 0 := by
    intro h
    rw [h, zero_mul, map_zero] at heq
    exact (mul_ne_zero ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 h_step_21322))
      heq.symm
  refine ⟨h_step_5815, ?_⟩
  obtain ⟨h_step_31128, h_step_6144⟩ := hτ d
  have hrel := eq_of_derivation_lem_452 S t hB τ hlip d
  have hw0 : S.aux_sym_6643 (D g * τ d) = S.aux_sym_6643 (g * D (τ d)) := by
    rw [map_mul, map_mul]
    have hc : S.aux_sym_6643 t ≠ 0 := (Valuation.ne_zero_iff _).2 ht
    apply mul_right_cancel₀ hc
    rw [map_mul] at heq
    calc S.aux_sym_6643 (D g) * S.aux_sym_6643 (τ d) * S.aux_sym_6643 t = (S.aux_sym_6643 (D g) * S.aux_sym_6643 t) * S.aux_sym_6643 (τ d) := by ac_rfl
      _ = S.aux_sym_6643 g * (S.aux_sym_6643 (τ d) * S.aux_sym_6643 (D t)) := by rw [heq]; ac_rfl
      _ = S.aux_sym_6643 g * S.aux_sym_6643 (D (τ d)) * S.aux_sym_6643 t := by rw [← hrel]; ac_rfl
  have hlg : aux_sym_6360 (S.w d (D g * τ d)) = aux_sym_6360 (S.w d (g * D (τ d))) := by
    rw [S.size, S.size, hw0]
  have n1 : S.w d (D g * τ d) ≠ 0 := (Valuation.ne_zero_iff _).2 (mul_ne_zero h_step_5815 h_step_31128)
  have aux_sym_6544 : S.w d (g * D (τ d)) ≠ 0 := (Valuation.ne_zero_iff _).2 (mul_ne_zero hg h_step_6144)
  rcases ((aux_sym_5149 _ _ n1 aux_sym_6544).2.2.2.2.1).1 (hlip d g) with h | ⟨-, h⟩
  · exact absurd hlg (ne_of_lt h)
  · rw [map_mul, map_mul,
      (aux_sym_5149 _ _ ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 h_step_6144)).2.1,
      (aux_sym_5149 _ _ ((Valuation.ne_zero_iff _).2 h_step_5815) ((Valuation.ne_zero_iff _).2 h_step_31128)).2.1]
      at h
    linarith

theorem le_of_derivation_lem_130 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (t : F) (hB : AuxNs1828 S t) (h_step_21322 : D t ≠ 0) (τ : S.Dir → F)
    (hτ : ∀ d, τ d ≠ 0 ∧ D (τ d) ≠ 0) (hlip : ∀ d g, S.w d (D g * τ d) ≤ S.w d (g * D (τ d)))
    (h1 : ∀ d, aux_sym_9748 (S.w d (τ d)) - aux_sym_9748 (S.w d (D (τ d))) ≤ 1)
    (g : F) (hg : g ≠ 0) (heq : S.aux_sym_6643 (D g * t) = S.aux_sym_6643 g * S.aux_sym_6643 (D t)) (d : S.Dir)
    (hz : aux_sym_9748 (S.w d g) = 0) : 0 ≤ aux_sym_9748 (S.w d (D g)) := by
  have h_step_5815 := (ne_zero_of_derivation_lem_28 S t hB h_step_21322 τ hτ hlip g hg heq d).1
  have h_step_20919 : S.aux_sym_6643 g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  obtain ⟨c, hc⟩ := S.scale g
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at hc
    exact h_step_20919 hc
  have hci : algebraMap K F c⁻¹ ≠ 0 := (map_ne_zero _).2 (inv_ne_zero hc0)
  have hA1 := aux_sym_5149 (1 : Γ) 1 one_ne_zero one_ne_zero
  have h_step_12116 : aux_sym_6360 (1 : Γ) = 0 := hA1.2.2.2.2.2.2.1
  have h_step_3834 : aux_sym_9748 (1 : Γ) = 0 := hA1.2.2.2.2.2.2.2
  have h_step_38221 : D (algebraMap K F c⁻¹ * g) = algebraMap K F c⁻¹ * D g := by
    rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
  have h_step_54725 : S.aux_sym_6643 (algebraMap K F c⁻¹ * g) = 1 := by
    rw [map_mul, hc, ← map_mul, ← RingHom.map_mul, inv_mul_cancel₀ hc0, map_one, map_one]
  have h_step_14825 : aux_sym_9748 (S.w d (algebraMap K F c⁻¹)) = 0 := S.const d _
  have h_step_39550 : S.w d (algebraMap K F c⁻¹) ≠ 0 := (Valuation.ne_zero_iff _).2 hci
  have h_step_36967 : S.w d (algebraMap K F c⁻¹ * g) = 1 := by
    have aux_sym_8036 : S.w d (algebraMap K F c⁻¹ * g) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (mul_ne_zero hci hg)
    refine (aux_sym_5149 _ _ aux_sym_8036 one_ne_zero).2.2.2.2.2.1 ?_ ?_
    · rw [S.size, h_step_54725, h_step_12116]
    · rw [map_mul, (aux_sym_5149 _ _ h_step_39550 ((Valuation.ne_zero_iff _).2 hg)).2.1, h_step_14825, hz,
        h_step_3834, add_zero]
  obtain ⟨c', hc'⟩ := S.value d _ (le_of_eq h_step_36967)
  set h := algebraMap K F c⁻¹ * g - algebraMap K F c' with hh
  have h_step_39816 : D h = algebraMap K F c⁻¹ * D g := by
    rw [hh, map_sub, Derivation.map_algebraMap, sub_zero, h_step_38221]
  have aux_sym_8602 : h ≠ 0 := by
    intro h0
    have := h_step_39816
    rw [h0, map_zero] at this
    exact mul_ne_zero hci h_step_5815 this.symm
  have h_step_23913 : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).2 aux_sym_8602
  have h_step_5740 : aux_sym_6360 (S.w d h) ≤ 0 := by
    rcases ((aux_sym_5149 _ _ h_step_23913 one_ne_zero).2.2.2.2.1).1 (le_of_lt hc') with h' | ⟨h', -⟩
    · linarith
    · linarith
  have h_step_5274 : S.aux_sym_6643 h ≤ 1 := by
    refine ((aux_sym_5149 _ _ ((Valuation.ne_zero_iff _).2 aux_sym_8602) one_ne_zero).2.2.2.2.1).2 ?_
    rw [h_step_12116, h_step_3834, S.aux_sym_4058, ← S.size d]
    rcases lt_or_eq_of_le h_step_5740 with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h', le_refl _⟩
  have h_step_26921 : S.aux_sym_6643 (D t) ≠ 0 := (Valuation.ne_zero_iff _).2 h_step_21322
  have h_step_31333 : S.aux_sym_6643 (D h * t) = S.aux_sym_6643 (D t) := by
    rw [h_step_39816, mul_assoc, map_mul, heq, ← mul_assoc, ← map_mul, h_step_54725, one_mul]
  have aux_sym_7917 : S.aux_sym_6643 (D h * t) ≤ S.aux_sym_6643 h * S.aux_sym_6643 (D t) := hB.2 h
  have h_step_17937 : S.aux_sym_6643 h * S.aux_sym_6643 (D t) ≤ S.aux_sym_6643 (D t) := mul_le_of_le_one_left' h_step_5274
  have h_step_9208 : S.aux_sym_6643 (D h * t) = S.aux_sym_6643 h * S.aux_sym_6643 (D t) :=
    le_antisymm aux_sym_7917 (by rw [h_step_31333]; exact h_step_17937)
  have h_step_669 : S.aux_sym_6643 h = 1 := by
    apply mul_right_cancel₀ h_step_26921
    rw [one_mul, ← h_step_9208, h_step_31333]
  have h_step_56208 : 1 ≤ aux_sym_9748 (S.w d h) := by
    by_contra hcon
    refine absurd hc'
      (not_lt.2 (((aux_sym_5149 _ _ one_ne_zero h_step_23913).2.2.2.2.1).2 (Or.inr ⟨?_, ?_⟩)))
    · rw [h_step_12116, S.size, h_step_669, h_step_12116]
    · rw [h_step_3834]; omega
  obtain ⟨-, hk⟩ := ne_zero_of_derivation_lem_28 S t hB h_step_21322 τ hτ hlip h aux_sym_8602 h_step_9208 d
  have h_step_19124 : aux_sym_9748 (S.w d (D h)) = aux_sym_9748 (S.w d (D g)) := by
    rw [h_step_39816, map_mul, (aux_sym_5149 _ _ h_step_39550 ((Valuation.ne_zero_iff _).2 h_step_5815)).2.1, h_step_14825,
      zero_add]
  have := h1 d
  linarith

theorem of_derivation_lem_68 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (t : F) (hB : AuxNs1828 S t) (h_step_21322 : D t ≠ 0) (τ : S.Dir → F)
    (hτ : ∀ d, τ d ≠ 0 ∧ D (τ d) ≠ 0) (hlip : ∀ d g, S.w d (D g * τ d) ≤ S.w d (g * D (τ d)))
    (X : Set S.Dir) (h1 : ∀ d, aux_sym_9748 (S.w d (τ d)) - aux_sym_9748 (S.w d (D (τ d))) ≤ 1)
    (h0 : ∀ d ∈ X, aux_sym_9748 (S.w d (τ d)) - aux_sym_9748 (S.w d (D (τ d))) ≤ 0) : auxDef_7427 S X := by
  refine ⟨t, hB, h_step_21322, fun g hg heq d => ?_⟩
  obtain ⟨-, hk⟩ := ne_zero_of_derivation_lem_28 S t hB h_step_21322 τ hτ hlip g hg heq d
  have ha : aux_sym_9748 (S.w d g) - 1 ≤ aux_sym_9748 (S.w d (D g)) := by
    have := h1 d
    linarith
  refine ⟨ha, fun h_step_30322 => ?_, fun hX => ?_⟩
  · rcases lt_or_eq_of_le h_step_30322 with hpos | aux_sym_6647
    · linarith
    · exact le_of_derivation_lem_130 S t hB h_step_21322 τ hτ hlip h1 g hg heq d aux_sym_6647.symm
  · have := h0 d hX
    linarith

theorem aux_iff_lem_221 (γ : Γ) (hγ : γ ≠ 0) (hl : aux_sym_6360 γ = 0) : aux_sym_9748 γ = 0 ↔ γ = 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  have hl' : (ofLex (Multiplicative.toAdd x)).1 = 0 := by simpa [aux_sym_6360] using hl
  have ho : aux_sym_9748 (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by simp [aux_sym_9748]
  rw [ho, neg_eq_zero, ← WithZero.coe_one, WithZero.coe_inj]
  constructor
  · intro h2
    have hy : ofLex (Multiplicative.toAdd x) = 0 := Prod.ext hl' h2
    have : Multiplicative.toAdd x = 0 := by simpa using congrArg toLex hy
    simpa using congrArg Multiplicative.ofAdd this
  · rintro rfl
    rfl

theorem iff_of_valuation_lem_33 {K F : Type} [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
    (aux_sym_6589 : aux_sym_9762 K v) (g : F) (hg : g ≠ 0) : aux_sym_9748 (v g) = 0 ↔ (v g ≤ 1 ∧ v g⁻¹ ≤ 1) := by
  have aux_sym_8036 : v g ≠ 0 := (Valuation.ne_zero_iff v).mpr hg
  rw [aux_iff_lem_221 (v g) aux_sym_8036 (aux_sym_6589.1 g), map_inv₀, inv_le_one₀ (zero_lt_iff.mpr aux_sym_8036)]
  exact ⟨fun h => ⟨h.le, h.ge⟩, fun h => le_antisymm h.1 h.2⟩

theorem iff_of_valuation_lem_44 {F : Type} [Field F] (v : Valuation F Γ) (g : F) (hg : g ≠ 0) :
    v g < 1 ↔ ¬ v g⁻¹ ≤ 1 := by
  have aux_sym_8036 : v g ≠ 0 := (Valuation.ne_zero_iff v).mpr hg
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.mpr aux_sym_8036), not_le]

theorem iff_of_valuation_lem_11 {K F : Type} [Field K] [Field F] [Algebra K F] (v v' : Valuation F Γ)
    (aux_sym_6589 : aux_sym_9762 K v) (hv' : aux_sym_9762 K v') (h : ∀ g, v g ≤ 1 ↔ v' g ≤ 1) (g : F) :
    (aux_sym_9748 (v g) ≠ 0 ↔ aux_sym_9748 (v' g) ≠ 0) ∧ (v g < 1 ↔ v' g < 1) := by
  by_cases hg : g = 0
  · subst hg
    simp
  refine ⟨?_, ?_⟩
  · rw [not_iff_not, iff_of_valuation_lem_33 v aux_sym_6589 g hg, iff_of_valuation_lem_33 v' hv' g hg, h g, h g⁻¹]
  · rw [iff_of_valuation_lem_44 v g hg, iff_of_valuation_lem_44 v' g hg, h g⁻¹]

theorem norm_le_of_prime_lem_10 (p : ℕ) [hp : Fact p.Prime] :
    ‖((p : ℕ) : PadicAlgCl p)‖ ≤ ‖((2 : ℕ) : PadicAlgCl p)‖ := by
  have h : ∀ n : ℕ, ‖((n : ℕ) : PadicAlgCl p)‖ = ‖((n : ℕ) : ℚ_[p])‖ := fun n => by
    rw [← PadicAlgCl.norm_extends p (n : ℚ_[p]), map_natCast]
  rw [h, h]
  by_cases h2 : p = 2
  · subst h2
    exact le_rfl
  · rw [(Padic.norm_natCast_eq_one_iff).2 ((Nat.coprime_primes hp.out Nat.prime_two).2 h2)]
    exact Padic.norm_p_lt_one.le

theorem alg_hom_le_of_valuation_derivation_lem_15 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} (A : AuxStruct20 l D) (s : A.I × PadicAlgCl p)
    {w : Valuation F Γ} (h_step_45986 : A.AuxNs465 s w) (x c : PadicAlgCl p) (hc : c ≠ 0)
    (hx : ‖x‖ ≤ ‖((2 : ℕ) : PadicAlgCl p)‖ * ‖c‖) :
    w (algebraMap _ F x) ≤ w ((2 : ℕ) : F) * w (algebraMap _ F c) := by
  have h2 : ((2 : ℕ) : F) = algebraMap _ F ((2 : ℕ) : PadicAlgCl p) := (map_natCast _ _).symm
  rw [h2, ← map_mul, ← map_mul]
  apply h_step_45986.2.2
  intro ρ _
  set V := (A.H s.1).v s.2 ρ
  by_cases hx0 : x = 0
  · rw [hx0, map_zero, map_zero]
    exact zero_le'
  have aux_sym_8036 : ((2 : ℕ) : PadicAlgCl p) * c ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 (by norm_num)) hc
  have h1 : V (algebraMap _ F x) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact (map_ne_zero _).2 hx0
  have h3 : V (algebraMap _ F (((2 : ℕ) : PadicAlgCl p) * c)) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact (map_ne_zero _).2 aux_sym_8036
  have hlg : aux_sym_6360 (V (algebraMap _ F x)) ≤
      aux_sym_6360 (V (algebraMap _ F (((2 : ℕ) : PadicAlgCl p) * c))) := by
    rw [(A.H s.1).norm, (A.H s.1).norm, norm_mul]
    exact Real.log_le_log (norm_pos_iff.2 hx0) hx
  have aux_sym_1338 : aux_sym_9748 (V (algebraMap _ F (((2 : ℕ) : PadicAlgCl p) * c))) ≤
      aux_sym_9748 (V (algebraMap _ F x)) := by
    rw [(A.H s.1).real, (A.H s.1).real]
  rw [(aux_sym_5149 _ _ h1 h3).2.2.2.2.1]
  rcases hlg.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, aux_sym_1338⟩

theorem of_valuation_derivation_lem_16 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : AuxStruct20 l D)
    (S : aux_sym_348 2 (PadicAlgCl p) F D) (d : S.Dir) (s : A.I × PadicAlgCl p)
    (hδ : S.δ d = (A.H s.1).δ s.2) (h_step_45986 : A.AuxNs465 s (S.w d)) (aux_sym_6772 : Set F)
    (aux_sym_9899 : A.valuationDef_6 aux_sym_6772 s (S.w d)) (v : Valuation F Γ) (aux_sym_6589 : aux_sym_9762 (PadicAlgCl p) v)
    (h_step_44515 : ∀ g, v g ≤ 1 ↔ (A.H s.1).u s.2 g ≤ 1) :
    AuxNs3697 2 (PadicAlgCl p) aux_sym_6772 (S.w d) (S.δ d) v := by
  set u := (A.H s.1).u s.2 with h_step_24134
  have hu : aux_sym_9762 (PadicAlgCl p) u := ((A.H s.1).place s.2 aux_sym_9899.1).1
  have aux_sym_5952 := iff_of_valuation_lem_11 v u aux_sym_6589 hu h_step_44515
  refine ⟨fun g hg => ⟨fun h => (h_step_44515 g).2 ((aux_sym_9899.2 g hg).2.1 h), fun c hc h =>
    (aux_sym_9899.2 g hg).2.2 c hc ((aux_sym_5952 (g - algebraMap _ F c)).2.1 h)⟩, ?_⟩
  intro g c hc h
  obtain ⟨t', aux_sym_799, aux_sym_4050⟩ := ((A.H s.1).centre s.2 g aux_sym_9899.1).2 c hc ((aux_sym_5952 _).2.1 h)
  refine ⟨t', ?_, ?_⟩
  · rw [hδ]
    exact (aux_sym_5952 _).2.2 aux_sym_799
  · rw [hδ, (A.H s.1).aux_sym_2745, ← map_sub]
    exact alg_hom_le_of_valuation_derivation_lem_15 A s h_step_45986 (t' - c * l c) c hc
      (aux_sym_4050.trans (mul_le_mul_of_nonneg_right (norm_le_of_prime_lem_10 p) (norm_nonneg _)))

theorem ne_zero_of_derivation_prime_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : AuxStruct20 l D)
    (hA : A.AuxNs3805) (hfl : aux_decl_37 D) (i : A.I) : D (A.z i) ≠ 0 := by
  obtain ⟨η, Φ, he, -, -⟩ := hA i
  intro h
  obtain ⟨c, hc⟩ := hfl.ker _ h
  exact he.free (hc ▸ isAlgebraic_algebraMap c)

end AuxNs3663

theorem AuxNs3663 : auxDef_7326 := by
  intro hN hS hF p _ F _ _ D hp l A h_step_20624 hfl base T hbase hT
  subst hp
  obtain ⟨t0, -⟩ := A.two A.root
  have h_step_18726 : D (A.z (A.aux_sym_2072 ⟨A.root, t0 true⟩).1) ≠ 0 := AuxNs3663.ne_zero_of_derivation_prime_lem A h_step_20624 hfl _
  let base' : Set F := insert (A.z (A.aux_sym_2072 ⟨A.root, t0 true⟩).1) (insert 1 base)
  have hsub : ∀ g ∈ base, g ∈ base' := fun g hg =>
    Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hg)
  let T' : A.I × PadicAlgCl 2 → Set F := fun s => T ((A.H s.1).δ s.2) (AuxNs3663.aux_sym_10444 A s)
  obtain ⟨N⟩ := hN 2 F D l A hfl base' T' (Set.Finite.insert _ (Set.Finite.insert _ hbase))
    (fun s => hT _ _)
  have hdir : ∀ x, Nonempty (N.S x).Dir := by
    apply AuxNs3663.nonempty_of_derivation_prime_lem_2 A N
    obtain ⟨x, d, -⟩ := N.full _ (Set.mem_insert _ _) 1
      (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (by simpa using h_step_18726)
    exact ⟨x, ⟨d⟩⟩
  have h_step_45986 : ∀ x (d : (N.S x).Dir), A.AuxNs465 (N.src ⟨x, d⟩) ((N.S x).w d) :=
    fun x d => (N.aux_sym_7026 ⟨x, d⟩).1
  have hδ : ∀ x (d : (N.S x).Dir), (N.S x).δ d = (A.H (N.src ⟨x, d⟩).1).δ (N.src ⟨x, d⟩).2 :=
    fun x d => (N.aux_sym_7026 ⟨x, d⟩).2.1
  have h_step_31253 : ∀ x (d : (N.S x).Dir),
      AuxNs3663.AuxNs998 (A.H (N.src ⟨x, d⟩).1).toAuxStruct28 (N.src ⟨x, d⟩).2
      (AuxNs3663.aux_decl_456 A (N.src ⟨x, d⟩)).1 (AuxNs3663.aux_decl_456 A (N.src ⟨x, d⟩)).2.1
      (AuxNs3663.aux_decl_456 A (N.src ⟨x, d⟩)).2.2 :=
    fun x d => AuxNs3663.of_derivation_prime_lem_2 hS rfl A h_step_20624 _ (h_step_45986 x d).1
  have hq : ∀ x (d : (N.S x).Dir), AuxNs3663.aux_sym_10444 A (N.src ⟨x, d⟩) =
      lift (A.z (N.src ⟨x, d⟩).1 - algebraMap _ F (N.src ⟨x, d⟩).2)
        (AuxNs3663.aux_decl_456 A (N.src ⟨x, d⟩)).1 (AuxNs3663.aux_decl_456 A (N.src ⟨x, d⟩)).2.1
        (AuxNs3663.aux_decl_456 A (N.src ⟨x, d⟩)).2.2 ((N.S x).δ d) := by
    intro x d
    rw [hδ x d]
    rfl
  have key : ∀ x (d : (N.S x).Dir),
      T ((N.S x).δ d) (AuxNs3663.aux_sym_10444 A (N.src ⟨x, d⟩)) = T' (N.src ⟨x, d⟩) := by
    intro x d
    rw [hδ x d]
  have hDz : ∀ x (d : (N.S x).Dir),
      D (A.z (N.src ⟨x, d⟩).1 - algebraMap _ F (N.src ⟨x, d⟩).2) = D (A.z (N.src ⟨x, d⟩).1) := by
    intro x d
    simp
  have aux_sym_8036 : ∀ x (d : (N.S x).Dir), A.z (N.src ⟨x, d⟩).1 - algebraMap _ F (N.src ⟨x, d⟩).2 ≠ 0 := by
    intro x d h
    have := (h_step_45986 x d).2.1
    rw [h, map_zero] at this
    simp [aux_sym_9748] at this
  refine ⟨{
    V := N.V
    finite := N.finite
    root := N.root
    S := N.S
    q := fun x d => AuxNs3663.aux_sym_10444 A (N.src ⟨x, d⟩)
    frob := ?_
    Edge := N.Edge
    symm := N.symm
    kinds := ?_
    edge := ?_
    conn := N.conn
    aux_sym_3986 := fun x => if N.core x then {d | A.drop (N.src ⟨x, d⟩) ((N.S x).w d) ≤ 0} else {N.up x}
    height := N.height
    fld_2792 := ?_
    side := ?_
    full := ?_
    marks := ?_ }, ?_, ?_⟩
  · intro x d
    try dsimp only
    rw [hq x d]
    exact AuxNs3663.alg_hom_of_derivation_prime_lem rfl hF (N.S x) d (A.H _).toAuxStruct28 _ _ _ (h_step_31253 x d)
      (h_step_45986 x d).2.1 (h_step_45986 x d).2.2
  · intro x d
    try dsimp only
    rw [key x d, hq x d]
    rcases N.kinds ⟨x, d⟩ with h | h | h
    · exact Or.inl h
    · obtain ⟨R, h1, h2⟩ := AuxNs3663.alg_hom_of_derivation_prime_lem_3 A hfl (N.S x) d (N.src ⟨x, d⟩) _ _ _
        (h_step_31253 x d) (hδ x d) base' h
      exact Or.inr (Or.inl ⟨R, fun g hg => h1 g (hsub g hg), h2⟩)
    · exact Or.inr (Or.inr (AuxNs3663.alg_hom_of_derivation_prime_lem_4 A hfl (N.S x) d (N.src ⟨x, d⟩) _ _ _
        (h_step_31253 x d) (hδ x d) _ h))
  · rintro ⟨x, d⟩ ⟨x', d'⟩ h
    obtain ⟨hs, len, hlen, hl⟩ := N.edge _ _ h
    refine ⟨?_, ?_, len, hlen, ?_⟩
    · try dsimp only
      rw [hδ x d, hδ x' d', hs]
    · try dsimp only
      rw [hs]
    · intro g hg
      try dsimp only at hg
      rw [key x d] at hg
      exact hl g hg
  · intro x
    obtain ⟨d0⟩ := hdir x
    refine AuxNs3663.of_derivation_lem_68 (N.S x)
      (A.z (N.src ⟨x, d0⟩).1 - algebraMap _ F (N.src ⟨x, d0⟩).2) ⟨?_, ?_⟩ ?_
      (fun d => A.z (N.src ⟨x, d⟩).1 - algebraMap _ F (N.src ⟨x, d⟩).2) ?_ ?_ _ ?_ ?_
    · exact AuxNs3663.alg_hom_of_derivation_prime_lem_5 (N.S x) d0 (A.H _).toAuxStruct28 _ _ _ (h_step_31253 x d0) (h_step_45986 x d0).2.1
        (h_step_45986 x d0).2.2
    · intro g
      rw [← map_mul]
      exact (AuxNs3663.le_of_derivation_lem_53 (N.S x) d0).1 _ _
        (AuxNs3663.alg_hom_le_of_valuation_derivation_lem_2 (A.H _).toAuxStruct28 _ (h_step_45986 x d0).2.2 g)
    · rw [hDz]
      exact AuxNs3663.ne_zero_of_derivation_prime_lem A h_step_20624 hfl _
    · intro d
      refine ⟨aux_sym_8036 x d, ?_⟩
      rw [hDz]
      exact AuxNs3663.ne_zero_of_derivation_prime_lem A h_step_20624 hfl _
    · intro d g
      exact AuxNs3663.alg_hom_le_of_valuation_derivation_lem_2 (A.H _).toAuxStruct28 _ (h_step_45986 x d).2.2 g
    · intro d
      rw [hDz]
      exact (N.aux_sym_7026 ⟨x, d⟩).2.2
    · intro d hd
      rw [hDz]
      by_cases hc : N.core x
      · simp only [hc, if_true, Set.mem_setOf_eq] at hd
        exact hd
      · simp only [hc, if_false, Set.mem_singleton_iff] at hd
        subst hd
        exact N.aux_sym_5571 x hc
  · rintro ⟨x, d⟩ ⟨x', d'⟩ h
    rcases N.side _ _ h with ⟨hc, hu, hh⟩ | ⟨hc, hu⟩ | ⟨hc, -, -, hdr, -⟩
    · right
      refine ⟨?_, hh⟩
      try dsimp only at hc hu ⊢
      rw [if_neg hc, hu]
    · left
      try dsimp only at hc hu ⊢
      rw [if_neg hc, hu]
      rfl
    · left
      try dsimp only at hc hdr ⊢
      rw [if_pos hc]
      exact hdr
  · intro g hg h hh hD
    exact N.full g (hsub g hg) h (hsub h hh) hD
  · rintro v aux_sym_6589 ⟨g, hg, aux_sym_1338⟩
    obtain ⟨i, a, aux_sym_7472, h_step_44515⟩ := A.all v aux_sym_6589 ⟨g, aux_sym_1338⟩
    have h_step_15650 : aux_sym_9748 ((A.H i).u a g) ≠ 0 :=
      (AuxNs3663.iff_of_valuation_lem_11 v _ aux_sym_6589 ((A.H i).place a aux_sym_7472).1 h_step_44515 g).1.1 aux_sym_1338
    obtain ⟨⟨x, d⟩, aux_sym_7598, aux_sym_9899⟩ := N.marks i a aux_sym_7472 ⟨g, hsub g hg, h_step_15650⟩
    refine ⟨x, d, ?_⟩
    try dsimp only
    rw [key x d]
    rw [← aux_sym_7598] at aux_sym_9899
    have h_step_16662 : ∀ g, v g ≤ 1 ↔ (A.H (N.src ⟨x, d⟩).1).u (N.src ⟨x, d⟩).2 g ≤ 1 := by
      rw [aux_sym_7598]
      exact h_step_44515
    exact AuxNs3663.of_valuation_derivation_lem_16 A (N.S x) d (N.src ⟨x, d⟩) (hδ x d) (h_step_45986 x d) _ aux_sym_9899 v aux_sym_6589
      h_step_16662
  · refine ⟨fun c => c * l c, fun x d c => ?_⟩
    try dsimp only
    rw [hδ x d, (A.H _).aux_sym_2745]
  · rintro v aux_sym_6589 ⟨g, hg, aux_sym_1338⟩
    obtain ⟨i, a, aux_sym_7472, h_step_44515⟩ := A.all v aux_sym_6589 ⟨g, aux_sym_1338⟩
    have h_step_15650 : aux_sym_9748 ((A.H i).u a g) ≠ 0 :=
      (AuxNs3663.iff_of_valuation_lem_11 v _ aux_sym_6589 ((A.H i).place a aux_sym_7472).1 h_step_44515 g).1.1 aux_sym_1338
    obtain ⟨⟨x, d⟩, aux_sym_7598, aux_sym_9899⟩ := N.marks i a aux_sym_7472 ⟨g, hsub g hg, h_step_15650⟩
    refine ⟨x, d, (A.H i).u a, h_step_44515, ?_⟩
    try dsimp only
    rw [key x d, hq x d]
    rw [← aux_sym_7598] at aux_sym_9899
    have hu : (A.H i).u a = (A.H (N.src ⟨x, d⟩).1).u (N.src ⟨x, d⟩).2 := by
      rw [aux_sym_7598]
    rw [hu]
    exact AuxNs3663.alg_hom_of_derivation_prime_lem_2 A hfl (N.S x) d (N.src ⟨x, d⟩) _ _ _ (h_step_31253 x d)
      (hδ x d) _ aux_sym_9899

end aux_sym_5167.AuxNs1603
