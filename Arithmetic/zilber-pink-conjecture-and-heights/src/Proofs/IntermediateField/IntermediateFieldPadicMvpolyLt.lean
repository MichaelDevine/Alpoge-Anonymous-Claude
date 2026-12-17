import Proofs.IntermediateField.IntermediateFieldValuationPadicMem
import Proofs.Padic.PadicPolyPowerSeriesIff2
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix62
import Proofs.Valuation.ValuationPadicMvpolyIff

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
namespace aux_sym_6671.AuxNs2111.AuxNs176
open Matrix MvPolynomial Filter IsLocalRing
open AuxNs6498 (aux_sym_10430 aux_sym_79 AuxStruct121 DerivationMatrixDetStruct aux_sym_360 AuxNs38 Lift)
attribute [local instance 10000] Ring.toIntAlgebra
variable {p : ℕ} [hp : Fact p.Prime] (u : aux_sym_10408 p)

theorem aux_decl_233 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.out.one_lt)
theorem aux_iff_lem_1180 {x : u.W} {n : ℕ} : (p : u.W) ^ n ∣ x ↔ u.v.ν x ≤ (p : ℝ)⁻¹ ^ n := by
  have p0 : (0 : ℝ) < (p : ℝ)⁻¹ ^ n := pow_pos (inv_pos.2 (Nat.cast_pos.2 u.v.hp.1.pos)) n
  have e : u.v.ν (p ^ n) = (p : ℝ)⁻¹ ^ n := by rw [map_pow, u.v.hp.2]
  refine ⟨fun ⟨y, k⟩ => ?_, fun h => ⟨⟨x / p ^ n, (u.hW _).2 ⟨div_mem ((u.hW x).1 x.2).1 (pow_mem (natCast_mem _ p) n), by
    rwa [map_div₀, e, div_le_one p0]⟩⟩, Subtype.ext (mul_div_cancel₀ x.1 (pow_ne_zero n (Nat.cast_ne_zero.2 u.v.hp.1.ne_zero))).symm⟩⟩
  rw [show x.1 = p ^ n * y from congrArg Subtype.val k, map_mul, e]
  exact mul_le_of_le_one_right p0.le ((u.hW y).1 y.2).2
theorem ideal_lem_2 : IsAdicComplete (Ideal.span {(p : u.W)}) u.W := by
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 p.cast_nonneg) (aux_decl_233 (p := p))
  simp only [aux_sym_158, aux_iff_lem_1180, sub_zero, AddSubgroupClass.coe_sub]
  refine ⟨fun x h => Subtype.ext (u.v.ν.eq_zero.1 ((ge_of_tendsto' t h).antisymm (u.v.ν.nonneg _))), fun f h => ?_⟩
  obtain ⟨a, l, k⟩ := u.aux_sym_7045 (fun n => f n) (squeeze_zero (fun _ => u.v.ν.nonneg _) (fun n => (u.v.ν.map_sub _ _).trans_le
    (h n.le_succ)) t)
  have b : ∀ n, u.v.ν (f n - a) ≤ (p : ℝ)⁻¹ ^ n := fun n => (ge_of_tendsto (l.const_add _) ((eventually_ge_atTop n).mono fun m e =>
    (u.v.ν.sub_le _ (f m) a).trans (add_le_add (h e) le_rfl))).trans_eq (add_zero _)
  refine ⟨⟨a, (u.hW a).2 ⟨k fun i => ((u.hW _).1 (f i).2).1, ?_⟩⟩, b⟩
  rw [← sub_add_cancel a (f 0)]
  exact (u.v.aux_sym_2268 _ _).trans (max_le ((u.v.ν.map_sub _ _).trans_le ((b 0).trans_eq (pow_zero _))) ((u.hW _).1 (f 0).2).2)
theorem aux_sym_3055 {x : u.W} : (p : u.W) ∣ x ↔ u.v.ν x < 1 := by
  rw [← pow_one (p : u.W), aux_iff_lem_1180, pow_one]
  exact ⟨fun h => h.trans_lt aux_decl_233, u.aux_sym_4978.1 _ ((u.hW x).1 x.2).1⟩
def aux_sym_2693 : ℤ_[p] →+* u.W := (u.j.comp PadicInt.Coe.ringHom).codRestrict u.W fun a =>
  (u.hW _).2 ⟨(u.hj _).1, (u.hj _).2.trans_le a.2⟩
variable {u} {u' : aux_sym_10408 p} {w : aux_sym_360 p}
def aux_sym_7007 (e : aux_sym_4191 u w) : u.W →+* w.V := u.W.subtype.codRestrict w.V fun a => (e _).2 ((u.hW _).1 a.2).2
theorem ideal_ring_hom_nonempty_lem (e : aux_sym_4191 u w) : Nonempty ((u.W ⧸ Ideal.span {(p : u.W)}) ≃+* ResidueField w.V) := by
  refine ⟨(Ideal.quotEquivOfEq (Ideal.ext fun x => ?_)).trans
    (RingHom.quotientKerEquivOfSurjective (f := (residue w.V).comp (aux_sym_7007 e)) fun r => ?_)⟩
  · exact Ideal.mem_span_singleton.trans ((aux_sym_3055 u).trans ((A.aux_sym_117 e).symm.trans (aux_lem_21176 (aux_sym_7007 e x))))
  · obtain ⟨a, rfl⟩ := residue_surjective r
    obtain ⟨b, m, l⟩ := u.aux_sym_4978.2 a ((e _).1 a.2)
    have t : b ∈ u.W := (u.hW b).2 ⟨m, (e _).1 (by simpa using sub_mem a.2 ((e _).2 l.le))⟩
    exact ⟨⟨b, t⟩, (sub_eq_zero.1 ((map_sub _ _ _).symm.trans ((aux_lem_21176 (a - aux_sym_7007 e ⟨b, t⟩)).1 ((A.aux_sym_117 e).2 l)))).symm⟩
def ringHomDef_11 {τ : aux_sym_5908} (h : AuxNs199 u u' τ) : u.W ≃+* u'.W := τ.restrict u.W u'.W fun x => by rw [u.hW, u'.hW, h.1, h.2]
theorem aux_lem_25044 {σ : aux_sym_5908} (h : σ ∈ u.G ∅) : AuxNs199 u u σ :=
  ⟨h.1, fun a => ⟨fun m => σ.injective (h.2.1 _ m) ▸ m, fun m => (h.2.1 a m).symm ▸ m⟩⟩
def auxDef_8454 (u u' : aux_sym_10408 p) : Prop := ∀ b, IsAlgebraic ℚ (u.j b) → u'.j b = u.j b
variable {D : AuxStruct54} {C : D.AuxNs171}
theorem aux_sym_8910 (fn : auxDef_5492) {d α τ y y₁ y₂} {a a' : aux_sym_5046 D.n ℤ_[p]} (hk : aux_sym_10430 D D d α) (i : ringHomDef_52 D α) (m : aux_sym_7954 C τ y y₁ a)
    (m' : aux_sym_7954 C τ (aux_sym_79 α y) y₂ a') (un : IsUnit (aux_decl_331 a)) (k : ringHomDef_52 D (aux_decl_331 a)) (k' : ringHomDef_52 D (aux_decl_331 a')) :
    ∃ β, aux_sym_10430 D D d β ∧ ringHomDef_52 D β ∧ y₂ = aux_sym_79 β y₁ := by
  obtain ⟨d0, h, α', h', e, -, den⟩ := hk
  obtain ⟨v, m, c⟩ := m
  obtain ⟨v', m', c'⟩ := m'
  obtain ⟨β, b, ⟨n, A, B, n0, l1, aux_sym_1247, l⟩, q⟩ := fn D D C C τ α y y₁ y₂ v v' h m m'
  have t : α'.map (Rat.cast : ℚ → ℝ) *ᵥ aux_sym_79 α y = y := by
    rw [aux_sym_79, mulVec_mulVec, ← Rat.coe_castHom, ← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]
  obtain ⟨β', b', ⟨n', A', B', h_step_50395, h_step_47956, h_step_32988, l'⟩, -⟩ := fn D D C C τ α' _ y₂ y₁ v' v h' m' (t.symm ▸ m)
  have r := alg_hom_eq_lem_64 n0 l1 aux_sym_1247 l c c'
  have r' := alg_hom_eq_lem_64 h_step_50395 h_step_47956 h_step_32988 l' c' c
  have o : β' * β = 1 := Matrix.map_injective (algebraMap ℚ ℚ_[p]).injective (un.mul_right_cancel (by
    show (β' * β).map _ * a.map _ = (1 : aux_sym_5046 D.n ℚ).map _ * a.map _
    rw [Matrix.map_mul, mul_assoc, ← r, ← mul_assoc, ← r', mul_assoc, ← Matrix.map_mul, e,
      Matrix.map_one _ (map_zero _) (map_one _), mul_one, one_mul]))
  obtain ⟨I, -, hI⟩ := C.inv _ _ _ _ m
  obtain ⟨I', -, hI'⟩ := C.inv _ _ _ _ m'
  exact ⟨β, ⟨d0, b, β', b', o, mul_eq_one_comm.1 o, fun i j => ⟨aux_lem_27155 n0 l1 aux_sym_1247 (l n n0) (hI n n0) (fun i j => (den i j).1) i j,
    aux_lem_27155 h_step_50395 h_step_47956 h_step_32988 (l' n' h_step_50395) (hI' n' h_step_50395) (fun i j => (den j i).2) j i⟩⟩,
    fun Q hQ => AuxStruct101.aux_sym_8784 un (k Q hQ) (k' Q hQ) (i Q hQ) r, q⟩
variable (C) (S : aux_sym_10408 p → (aux_sym_5908 → aux_sym_5046 D.n ℤ_[p]) → aux_sym_5046 D.n ℂ) (Q : MvPolynomial (Fin D.n) ℚ)
structure AuxStruct232 (z : ℂ) : Prop where
  al : IsAlgebraic ℚ z
  aux_sym_10622 : ∀ F : Subfield ℂ, z ∈ F → C.ζ 3 ∈ F
  aux_sym_1372 : ∀ (τ : aux_sym_5908) y y' v, τ z = z → C.AuxNs1714 τ y y' v → ∃ a : aux_sym_5046 D.n ℤ_[p], aux_sym_7954 C τ y y' a ∧ IsUnit (aux_decl_331 a) ∧ ringHomDef_52 D (aux_decl_331 a)
  ex : ∀ (u : aux_sym_10408 p) y, AuxNs243 C u.K y → ∃! θ, Val C S u y θ
  m1 : ∀ (u u' : aux_sym_10408 p) τ y y' θ θ' (a : aux_sym_5046 D.n ℤ_[p]), AuxNs199 u u' τ → aux_sym_7954 C τ y y' a → ringHomDef_52 D (aux_decl_331 a) → Val C S u y θ → Val C S u' y' θ' →
    aeval θ' Q = τ (aeval θ Q)
  aux_sym_1112 : ∀ (u : aux_sym_10408 p) j α y θ θ', aux_sym_10430 D D (p ^ j) α → ringHomDef_52 D α → Val C S u y θ → Val C S u (aux_sym_79 α y) θ' → aeval θ' Q = aeval θ Q
  aux_sym_9946 : ∀ (u : aux_sym_10408 p) y θ i (η : ℝ), Val C S u y θ → C.θ 3 y i ≠ 0 → 0 < η → ∃ ε : ℝ, 0 < ε ∧ ∀ y' θ', Val C S u y' θ' →
    (∀ j, u.v.ν (C.θ 3 y' j / C.θ 3 y' i - C.θ 3 y j / C.θ 3 y i) < ε) → u.v.ν (aeval θ' Q - aeval θ Q) < η
  aux_sym_3354 : ∀ (u : aux_sym_10408 p) a, ((∀ σ ∈ u.G ∅, σ a = a) → a ∈ u.K) ∧ (a ∈ u.K → u.v.σ a = a → a ∈ u.j.range)
def aux_sym_5849 (u : aux_sym_10408 p) (v : Fin (C.r 3) → ℂ) (q : ℂ) : Prop := ∃ y θ, aux_sym_3628 C y v ∧ Val C S u y θ ∧ q = aeval θ Q
variable {C S Q} {z : ℂ}
theorem AuxStruct232.pm (X : AuxStruct232 C S Q z) {τ : aux_sym_5908} (h : τ z = z) {y y' v v'} (a : aux_sym_3628 C y v) (a' : aux_sym_3628 C y' v') (e : ∀ j, τ (v j) = v' j) :
    ∃ a : aux_sym_5046 D.n ℤ_[p], aux_sym_7954 C τ y y' a ∧ IsUnit (aux_decl_331 a) ∧ ringHomDef_52 D (aux_decl_331 a) :=
  (a.aux_sym_6215 a' (X.aux_sym_10622 (RingHom.eqLocusField τ.toRingHom (RingHom.id ℂ)) h) e).elim fun v => X.aux_sym_1372 τ y y' v h
theorem AuxStruct232.aux_sym_192 (X : AuxStruct232 C S Q z) {τ : aux_sym_5908} (i : AuxNs199 u u' τ) (h : τ z = z) {v v' q q'} (e : ∀ j, τ (v j) = v' j) (a : aux_sym_5849 C S Q u v q)
    (a' : aux_sym_5849 C S Q u' v' q') : q' = τ q := by
  obtain ⟨y, θ, a, b, rfl⟩ := a
  obtain ⟨y', θ', a', b', rfl⟩ := a'
  obtain ⟨g, m, -, k⟩ := X.pm h a a' e
  exact X.m1 u u' τ y y' θ θ' g i m k b b'
theorem AuxStruct232.val (X : AuxStruct232 C S Q z) (h : z ∈ u.K) {y v} (a : aux_sym_3628 C y v) (e : ∀ j, v j ∈ u.K) : ∃ θ, Val C S u y θ :=
  (X.ex u y ⟨a.1, X.aux_sym_10622 _ h, fun i j => by
    have := a.aux_decl_448 j i
    rw [aux_sym_638] at this
    rw [this]; exact div_mem (e i) (e j)⟩).exists
variable {s : AuxNs38} {K : IntermediateField ℚ ℂ} {N : ℕ} {𝒢 : Set (DerivationMatrixDetStruct C s K N)} {𝔱 : aux_sym_5898 D.n} {𝒜 : Set (AuxStruct121 w C s 3)}
  (A : AuxNs573 𝒢 𝔱 𝒜) (aux_sym_9569 : aux_sym_4191 u w) (hK : ∀ a ∈ K, a ∈ u.j.range) {b : AuxStruct121 w C s 3} (hb : b ∈ 𝒜) {g : DerivationMatrixDetStruct C s K N} {ι : g.R →+* b.R}
  (aux_sym_10943 : aux_sym_1699 b g ι)
include A aux_sym_9569 hK hb aux_sym_10943
theorem AuxNs573.aux_sym_8060 (aux_sym_4870 : auxDef_8454 u u') (x : b.R →+* u'.W) : ∃ y E, g.aux_sym_7508 (u'.W.subtype.comp (x.comp ι)) y E := (g.all _).2 fun a => by
  obtain ⟨β, e⟩ := hK _ (a : K).2
  have v : ∀ ξ : b.R →+* w.V, (ξ (ι (g.o a)) : ℂ) = u.j β := fun ξ => by
    obtain ⟨y, E, o⟩ := A.all b hb ξ
    exact ((g.all _).1 ⟨y, aux_sym_10943 ξ y E o⟩ a).trans e.symm
  haveI := A.dom b hb
  obtain ⟨ξ, -⟩ := A.aux_sym_4091 hb (r := 1) fun h => one_ne_zero ((map_one _).symm.trans (aux_lem_436.2 h))
  let α : ℤ_[p] := ⟨β, (u.hj β).2.symm.trans_le ((congrArg u.v.ν (v ξ)).symm.trans_le ((aux_sym_9569 _).1 (ξ _).2))⟩
  have := aux_sym_2745 (ideal_lem_2 u') (aux_sym_2693 u') (α := α) (r := ι (g.o a)) (fun n => A.of_ring_hom_lem_32 hb n fun ξ => by
    have t := map_dvd ((aux_sym_7007 aux_sym_9569).comp (aux_sym_2693 u)) (Ideal.mem_span_singleton.1 (α.appr_spec n))
    rw [map_pow, map_natCast, map_sub, map_natCast, dvd_sub_comm] at t
    rwa [map_sub, map_natCast, show ξ (ι (g.o a)) = (aux_sym_7007 aux_sym_9569).comp (aux_sym_2693 u) α from Subtype.ext (v ξ)]) x
  have al : IsAlgebraic ℚ ((a : K) : ℂ) := ((a.isIntegral_coe.tower_top (A := ℚ)).isAlgebraic).algHom K.val
  exact (congrArg Subtype.val this).trans ((aux_sym_4870 β (e.symm ▸ al)).trans e)
variable (aut : aux_sym_9078.F.auxDef_11238) (aux_sym_7294 : mvpolyPowerSeriesIdealDef) (fn : auxDef_5492) {α : ℤ_[p]} (X : AuxStruct232 C S Q (u.j α)) {φ : b.R →+* b.R} {δ : aux_sym_5046 D.n ℚ} {n : ℕ}
  (aux_sym_4565 : Lift b φ) (hk : aux_sym_10430 D D (p ^ n) δ) (h_step_28898 : ringHomDef_52 D δ)
  (aux_sym_9748 : ∀ x y E, b.aux_sym_7508 x y E → ∃ γ ∈ D.aux_sym_5807 3, ∃ E', b.aux_sym_7508 (x.comp φ) (aux_sym_79 δ (aux_sym_47 γ y)) E')
include aut aux_sym_7294 fn X hk h_step_28898 aux_sym_9748
omit hK in
theorem AuxNs573.aux_sym_7728 (aux_sym_4870 : auxDef_8454 u u') (x : b.R →+* u'.W) (aux_sym_9412 : ∀ r, (p : u'.W) ∣ x r → (p : b.R) ∣ r) {q q'}
    (a : aux_sym_5849 C S Q u' (fun l => x (ι (g.f l))) q) (a' : aux_sym_5849 C S Q u' (fun l => x (φ (ι (g.f l)))) q') : q' = q := by
  obtain ⟨y, θ, a, v, rfl⟩ := a
  obtain ⟨y', θ', a', v', rfl⟩ := a'
  haveI := A.dom b hb
  haveI := aux_sym_6671.AuxNs3605.G.aux_lem_7046 u
  obtain ⟨l1, aux_sym_1247⟩ := aux_sym_7294 p u w aux_sym_9569 _ b.R b.t ⟨b.aux_sym_6746, b.aux_sym_7045⟩ (A.dom b hb) b.aux_sym_4369
  obtain ⟨ξ, -⟩ := A.aux_sym_4091 hb (r := 1) fun h => one_ne_zero ((map_one _).symm.trans (aux_lem_436.2 h))
  obtain ⟨ξ, m, -⟩ := l1 ((residue w.V).comp ξ)
  obtain ⟨F, -, hF⟩ := aux_sym_1247 ((w.V.subtype.comp ξ).codRestrict u.W fun r => (u.hW _).2 ⟨m r, (aux_sym_9569 _).1 (ξ r).2⟩)
  obtain ⟨r₀, h₀⟩ := aux_decl_910 b.aux_sym_7045 α
  let r : Option (Fin (C.r 3) ⊕ Fin (C.r 3)) → b.R := fun o => o.elim r₀ (Sum.elim (fun l => ι (g.f l)) fun l => φ (ι (g.f l)))
  obtain ⟨ξ, h⟩ := of_ideal_lem_41 ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).1 (aux_sym_6671.AuxNs3605.G.aux_ne_zero_lem_766 u).1) (ideal_lem_2 u) (aux_sym_2693 u)
    (fun _ _ e => Subtype.ext (u.j.injective (congrArg Subtype.val e))) b.aux_sym_7045 F hF fun P : MvPolynomial _ ℤ => aeval r P
  obtain ⟨τ, t⟩ := ring_hom_complex_eq_of_mvpoly_lem_2 (fun L c => (aut L c).1) r (u.W.subtype.comp ξ) (u'.W.subtype.comp x) (fun P e => h P (Subtype.ext e))
    (Subtype.val_injective.comp ((injective_iff_map_eq_zero x).2 fun r e => by_contra fun n => by
      obtain ⟨k, r', rfl, d⟩ := aux_sym_111 b.aux_sym_7045 n
      rw [map_mul, map_pow, map_natCast, mul_eq_zero, or_iff_right (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero))] at e
      exact d (aux_sym_9412 _ (e.symm ▸ dvd_zero _))))
  have aux_sym_3795 : τ (u.j α) = u.j α := (congrArg (fun a : u.W => τ a) (aux_sym_2745 (ideal_lem_2 u) (aux_sym_2693 u) h₀ ξ)).symm.trans ((t none).trans
    ((congrArg Subtype.val (aux_sym_2745 (ideal_lem_2 u') (aux_sym_2693 u') h₀ x)).trans (aux_sym_4870 _ X.al)))
  obtain ⟨y₀, E, o⟩ := A.all b hb ((aux_sym_7007 aux_sym_9569).comp ξ)
  obtain ⟨γ, hγ, E', o'⟩ := aux_sym_9748 _ _ _ o
  obtain ⟨c, m, un, k⟩ := X.pm aux_sym_3795 ((aux_sym_1588 aux_sym_10943.aux_sym_1184 o).aux_sym_47 hγ) a fun l => t (some (.inl l))
  obtain ⟨c', m', -, k'⟩ := X.pm aux_sym_3795 (aux_sym_1588 aux_sym_10943.aux_sym_1184 o') a' fun l => t (some (.inr l))
  obtain ⟨β, h1, h2, rfl⟩ := aux_sym_8910 fn hk h_step_28898 m m' un k k'
  exact X.aux_sym_1112 u' n β y θ θ' h1 h2 v v'
include aux_sym_4565
theorem AuxNs573.aux_decl_336 (aux_sym_4870 : auxDef_8454 u u') (x₀ : b.R →+* u'.W) (aux_sym_9412 : ∀ r, (p : u'.W) ∣ x₀ r → (p : b.R) ∣ r) : ∃ q : ℚ_[p],
    ∀ x : b.R →+* u'.W, (∀ f, (p : u'.W) ∣ x f - x₀ f) → ∀ q', aux_sym_5849 C S Q u' (fun l => x (ι (g.f l))) q' ↔ q' = u'.j q := by
  have aux_sym_5621 : u'.j α = u.j α := aux_sym_4870 _ X.al
  have h_step_53987 : u.j α ∈ u'.K := aux_sym_5621 ▸ (u'.hj _).1
  have aux_sym_2124 : ∀ x : b.R →+* u'.W, ∃ q, aux_sym_5849 C S Q u' (fun l => x (ι (g.f l))) q := fun x => by
    obtain ⟨y, E, o⟩ := A.aux_sym_8060 aux_sym_9569 hK hb aux_sym_10943 aux_sym_4870 x
    obtain ⟨θ, v⟩ := X.val h_step_53987 (aux_lem_24538 o) fun j => ((u'.hW _).1 (x _).2).1
    exact ⟨_, y, θ, aux_lem_24538 o, v, rfl⟩
  have one : ∀ x : b.R →+* u'.W, (x (ι (g.f g.i)) : ℂ) = 1 := fun x => by
    obtain ⟨y, E, o⟩ := A.aux_sym_8060 aux_sym_9569 hK hb aux_sym_10943 aux_sym_4870 x
    exact ((ne_zero_of_ring_hom_complex_lem_5 o).2.2 _).trans (div_self (ne_zero_of_ring_hom_complex_lem_5 o).2.1)
  choose a ha using aux_sym_2124
  have h_step_43354 : AuxNs199 u' u' u'.v.σ := ⟨fun a => (u'.v.fr a).1, u'.aux_sym_484⟩
  have aux_sym_10777 : u'.v.σ (u.j α) = u.j α := aux_sym_5621 ▸ AuxNs2111.A.eq_of_ring_hom_complex_lem u' u' u'.v.σ.toRingHom h_step_43354.1 _
  obtain ⟨c1, c2⟩ := AuxNs176.aux_decl_336 (ideal_lem_2 u') (ringHomDef_11 h_step_43354) (fun a => (aux_sym_3055 u').2 ((u'.v.fr a).2 ((u'.hW _).1 a.2).2)) φ
    (fun f => Ideal.mem_span_singleton.1 (aux_sym_4565 f)) u'.v.ν u'.v.σ h_step_43354.1 a x₀ (fun x h => (X.aux_sym_192 h_step_43354 aux_sym_10777
      (fun l => congrArg Subtype.val ((ringHomDef_11 h_step_43354).apply_symm_apply (x (φ (ι (g.f l))))))
      (ha (((ringHomDef_11 h_step_43354).symm.toRingHom.comp x).comp φ)) (ha (x.comp φ))).symm.trans
      (A.aux_sym_7728 aux_sym_9569 hb aux_sym_10943 aut aux_sym_7294 fn X hk h_step_28898 aux_sym_9748 aux_sym_4870 x (fun r d => aux_sym_9412 r (by simpa using d.sub (h r))) (ha x) (ha (x.comp φ))))
    fun x η h => by
      obtain ⟨y, θ, pt, v, e⟩ := ha x
      obtain ⟨ε, e0, H⟩ := X.aux_sym_9946 u' y θ g.i η v (fun n => by simpa [aux_sym_638, n, one] using pt.aux_decl_448 g.i g.i) h
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one e0 (aux_decl_233 (p := p))
      refine ⟨N, fun x' d => ?_⟩
      obtain ⟨y', θ', aux_sym_2431, v', e'⟩ := ha x'
      rw [e, e']
      refine H y' θ' v' fun j => ?_
      have t := pt.aux_decl_448 g.i j
      have t' := aux_sym_2431.aux_decl_448 g.i j
      simp only [aux_sym_638, one, div_one] at t t'
      rw [t, t']
      exact ((aux_iff_lem_1180 u').1 (d _)).trans_lt hN
  obtain ⟨q, hq⟩ := (X.aux_sym_3354 u' _).2 ((X.aux_sym_3354 u' _).1 fun σ h => (X.aux_sym_192 (aux_lem_25044 h) (h.2.1 _ h_step_53987)
    (fun l => h.2.1 _ ((u'.hW _).1 (x₀ _).2).1) (ha x₀) (ha x₀)).symm) c2
  refine ⟨q, fun x h q' => ?_⟩
  rw [hq, ← c1 x h]
  exact ⟨X.aux_sym_192 (τ := RingEquiv.refl ℂ) ⟨fun _ => rfl, fun _ => Iff.rfl⟩ rfl (fun _ => rfl) (ha x), fun e => e ▸ ha x⟩
theorem AuxNs573.aux_sym_3790 (aux_sym_6348 : mvpolyComplexAevalDef_5) (e : PowerSeries u.W →+* ℂ) : ∃ q : ℚ_[p], ∀ (u' : aux_sym_10408 p) s' (x : b.R →+* u'.W) q', AuxNs789 u e u' s' →
    auxDef_8454 u u' → (∀ r, (p : u'.W) ∣ x r → (p : b.R) ∣ r) → aux_sym_5849 C S Q u' (fun l => x (ι (g.f l))) q' → q' = u'.j q := by
  by_cases h : ∃ (u₁ : aux_sym_10408 p) (s₁ : ℂ →+* ℂ) (x₁ : b.R →+* u₁.W), AuxNs789 u e u₁ s₁ ∧ auxDef_8454 u u₁ ∧ ∀ r, (p : u₁.W) ∣ x₁ r → (p : b.R) ∣ r
  swap
  · exact ⟨0, fun u' s' x _ a b c => absurd ⟨u', s', x, a, b, c⟩ h⟩
  obtain ⟨u₁, s₁, x₁, g₁, a₁, i₁⟩ := h
  obtain ⟨q, hq⟩ := A.aux_decl_336 aux_sym_9569 hK hb aux_sym_10943 aut aux_sym_7294 fn X aux_sym_4565 hk h_step_28898 aux_sym_9748 a₁ x₁ i₁
  refine ⟨q, fun aux_sym_2424 s₂ x₂ q' g₂ a₂ i₂ v => ?_⟩
  obtain ⟨_, aux_sym_4369, -⟩ := b.aux_sym_4369
  obtain ⟨m, t, ht⟩ := aux_sym_1281 aux_sym_4369
  choose r hr using fun i => Ideal.Quotient.mk_surjective (t i)
  have key : ∀ (u' : aux_sym_10408 p) (x : b.R →+* u'.W), (∀ r, (p : u'.W) ∣ x r → (p : b.R) ∣ r) → ∀ h : MvPolynomial (Fin m) ℤ,
      u'.v.ν (aeval (fun i => (x (r i) : ℂ)) h) < 1 ↔ (p : b.R) ∣ aeval r h := fun u' x i h => by
    rw [← show ((x (aeval r h) : u'.W) : ℂ) = aeval (fun i => (x (r i) : ℂ)) h from aeval_eq_of_mvpoly_ring_hom_lem_10 (u'.W.subtype.comp x) r h, ← aux_sym_3055]
    exact ⟨i _, fun d => by simpa only [map_natCast] using map_dvd x d⟩
  obtain ⟨τ, iso, c⟩ := aux_sym_6348 p u e aux_sym_2424 u₁ s₂ s₁ (Fin m) (fun i => x₂ (r i)) (fun i => x₁ (r i)) g₂ g₁
    (fun i => ⟨((aux_sym_2424.hW _).1 (x₂ _).2).2, ((u₁.hW _).1 (x₁ _).2).2⟩) fun h => (key aux_sym_2424 x₂ i₂ h).trans (key u₁ x₁ i₁ h).symm
  let x := (ringHomDef_11 iso).toRingHom.comp x₂
  have cg : aux_sym_7848 p x = aux_sym_7848 p x₁ := ht _ _ _ fun i => by
    rw [← hr i]
    exact Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ((aux_sym_3055 u₁ (x := x (r i) - x₁ (r i))).2 (c i)))
  have aux_sym_4182 := AuxNs2111.A.eq_of_ring_hom_complex_lem aux_sym_2424 u₁ τ.toRingHom iso.1
  have := X.aux_sym_192 iso ((congrArg τ (a₂ _ X.al)).symm.trans ((aux_sym_4182 _).trans (a₁ _ X.al))) (fun _ => rfl) v
    ((hq x (fun f => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (DFunLike.congr_fun cg (aux_sym_8633 p _ f)))) _).2 rfl)
  exact τ.injective (this.symm.trans (aux_sym_4182 q).symm)

end aux_sym_6671.AuxNs2111.AuxNs176
