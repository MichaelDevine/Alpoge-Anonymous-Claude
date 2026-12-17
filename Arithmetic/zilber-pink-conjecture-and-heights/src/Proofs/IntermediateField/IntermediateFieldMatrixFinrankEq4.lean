import Mathlib
import Proofs.Derivation.DerivationMvpolyMatrixDefs4
import Proofs.Derivation.DerivationMatrixDetEq10
import Proofs.Derivation.DerivationMvpolyPolyIff3
import Proofs.Derivation.DerivationMatrixDetEq12
import Proofs.Complex.RingHomAlgHomComplexMem

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_7961
open Matrix Filter Topology
open aux_sym_4702 (aux_sym_6157 AuxNs895 Is aux_sym_4014)

theorem aux_eq_lem_4734 {T : aux_sym_6157} {D : AuxStruct54} {o : AuxNs895 T D} {C : D.AuxNs171} {m : T.aux_sym_6412} (h : Is o 1 C 3 m) :
    ∀ γ ∈ m.Γ, ∃ β ∈ D.aux_sym_5807 3, o.mat γ = aux_sym_5088 β := by
  intro γ hγ
  obtain ⟨β, hβ, e⟩ := (h.aux_sym_5807 γ).1 hγ
  exact ⟨β, hβ, by rw [one_mul, mul_one] at e; rw [e]; rfl⟩

section
variable {D : AuxStruct54} {K : aux_sym_2962.AuxStruct76 D} (μ : aux_sym_601 K)
def AuxNs6391 (y : aux_sym_3583 D.n ℝ) (a : μ.M) (z : ℂ) : Prop := a ∈ μ.O y ∧ μ.val y a = z
variable {μ} {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) {a a' : μ.M} {z z' : ℂ}
include hy
theorem AuxNs6391.add (h : AuxNs6391 μ y a z) (h' : AuxNs6391 μ y a' z') : AuxNs6391 μ y (a + a') (z + z') :=
  let ⟨ε, e⟩ := (μ.hom y hy).1
  ⟨add_mem h.1 h'.1, (e (⟨a, h.1⟩ + ⟨a', h'.1⟩)).symm.trans (by rw [map_add, e, e, h.2, h'.2])⟩
theorem AuxNs6391.mul (h : AuxNs6391 μ y a z) (h' : AuxNs6391 μ y a' z') : AuxNs6391 μ y (a * a') (z * z') :=
  let ⟨ε, e⟩ := (μ.hom y hy).1
  ⟨mul_mem h.1 h'.1, (e (⟨a, h.1⟩ * ⟨a', h'.1⟩)).symm.trans (by rw [map_mul, e, e, h.2, h'.2])⟩
theorem AuxNs6391.const (z : ℂ) : AuxNs6391 μ y (algebraMap ℂ μ.M z) z :=
  let ⟨ε, e⟩ := (μ.hom y hy).1
  ⟨algebraMap_mem _ z, (e (algebraMap ℂ _ z)).symm.trans (ε.commutes z)⟩
theorem AuxNs6391.aux_sym_256 : AuxNs6391 μ y 0 0 := map_zero (algebraMap ℂ μ.M) ▸ AuxNs6391.const hy 0
theorem AuxNs6391.aux_sym_62 : AuxNs6391 μ y 1 1 := map_one (algebraMap ℂ μ.M) ▸ AuxNs6391.const hy 1
theorem AuxNs6391.smul (s : ℂ) (h : AuxNs6391 μ y a z) : AuxNs6391 μ y (s • a) (s * z) :=
  Algebra.smul_def s a ▸ (AuxNs6391.const hy s).mul hy h
theorem AuxNs6391.aux_sym_191 (h : AuxNs6391 μ y a z) : AuxNs6391 μ y (-a) (-z) := by simpa using h.smul hy (-1)
theorem AuxNs6391.aux_sym_82 (h : AuxNs6391 μ y a z) (hz : z ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact hz (h.2.symm.trans (AuxNs6391.aux_sym_256 hy).2)
theorem AuxNs6391.aux_decl_130 (h : AuxNs6391 μ y a z) (hz : z ≠ 0) : AuxNs6391 μ y a⁻¹ z⁻¹ := by
  have m : a⁻¹ ∈ μ.O y := ((μ.hom y hy).2.2.2 a h.1).1 (h.2.symm ▸ hz)
  have p := h.mul hy (⟨m, rfl⟩ : AuxNs6391 μ y a⁻¹ (μ.val y a⁻¹))
  rw [mul_inv_cancel₀ (h.aux_sym_82 hy hz)] at p
  refine ⟨m, ?_⟩
  have q : z * μ.val y a⁻¹ = 1 := p.2.symm.trans (AuxNs6391.aux_sym_62 hy).2
  exact eq_inv_of_mul_eq_one_right q
theorem AuxNs6391.aux_sym_39 {ι : Type} {a : ι → μ.M} {z : ι → ℂ} (h : ∀ i, AuxNs6391 μ y (a i) (z i)) (s : Finset ι) :
    AuxNs6391 μ y (∑ i ∈ s, a i) (∑ i ∈ s, z i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using AuxNs6391.aux_sym_256 hy
  | cons i s m ih => rw [Finset.sum_cons, Finset.sum_cons]; exact (h i).add hy ih
theorem eq_of_eventually_nhds_lem_2 (h : ∀ᶠ x in 𝓝[D.X] y, ∃ z, AuxNs6391 μ x a z ∧ AuxNs6391 μ x a' z) : a = a' := by
  have e : ∀ᶠ x in 𝓝[D.X] y, AuxNs6391 μ x (a + -a') 0 := (h.and self_mem_nhdsWithin).mono fun x ⟨⟨z, p, q⟩, m⟩ =>
    add_neg_cancel z ▸ p.add m (q.aux_sym_191 m)
  exact add_neg_eq_zero.1 (((μ.hom y hy).2.2.2 _ (e.self_of_nhdsWithin hy).1).2.2.2.2.1 (e.mono fun x p => p.2))
end

section
variable {T : aux_sym_6157} {D : AuxStruct54} (o : AuxNs895 T D)
def aux_sym_3821 (F : T.R) : aux_sym_3583 D.n ℝ → ℂ := fun y => T.ev (o.sec y) F
theorem aux_eq_lem_1122 (F G : T.R) (y : aux_sym_3583 D.n ℝ) : aux_sym_3821 o (F * G) y = aux_sym_3821 o F y * aux_sym_3821 o G y := map_mul _ _ _
theorem aux_eq_lem_5669 (F G : T.R) (y : aux_sym_3583 D.n ℝ) : aux_sym_3821 o (F + G) y = aux_sym_3821 o F y + aux_sym_3821 o G y := map_add _ _ _
theorem aux_eq_lem_8991 (y : aux_sym_3583 D.n ℝ) : aux_sym_3821 o 1 y = 1 := map_one _
theorem aux_mem_lem_2616 {j : ℕ} {F : T.R} (hF : T.aux_sym_235 j F) : aux_sym_3821 o F ∈ D.aux_sym_4913 := by
  obtain ⟨A, hA, hf⟩ := T.aux_sym_10587 F
  obtain ⟨M, hM, hM'⟩ := (o.op A).1 hA
  exact ((o.aux_sym_4243 M j (aux_sym_3821 o F) hM).2 ⟨1, fun _ => 1, fun _ => F,
    fun _ => ⟨hF, fun a γ hγ e => hf a (hM' a γ hγ e)⟩, fun y _ => by simp [aux_sym_3821]⟩).1
theorem aux_mem_lem_2167 (x : T.X) : o.pr x ∈ D.X := by rw [← o.im.1]; exact Set.mem_range_self x
theorem complex_eq_lem_758 (x : T.X) : ∃ s : ℂˣ, o.sec (o.pr x) = s • x :=
  (o.im.2 x (o.sec (o.pr x))).1 (o.sc _ (aux_mem_lem_2167 o x)).1.symm
theorem complex_eq_lem_545 (x : T.X) : ∃ s : ℂˣ, ∀ {j'} {F' : T.R}, T.aux_sym_235 j' F' →
    aux_sym_3821 o F' (o.pr x) = s.1 ^ j' * T.ev x F' := by
  obtain ⟨s, e⟩ := complex_eq_lem_758 o x
  exact ⟨s, fun {j'} {F'} h => by rw [aux_sym_3821, e]; exact h s x⟩
theorem aux_lem_18150 : T.aux_sym_235 0 (1 : T.R) := fun s x => by simp
theorem aux_lem_5361 (j : ℕ) : T.aux_sym_235 j (0 : T.R) := fun s x => by simp
theorem aux_lem_20664 {j j' : ℕ} {F G : T.R} (hF : T.aux_sym_235 j F) (hG : T.aux_sym_235 j' G) : T.aux_sym_235 (j + j') (F * G) := fun s x => by
  have a := hF s x
  have b := hG s x
  simp only at a b ⊢
  rw [map_mul, map_mul, a, b, pow_add]; ring
theorem aux_lem_19092 {j : ℕ} {F G : T.R} (hF : T.aux_sym_235 j F) (hG : T.aux_sym_235 j G) : T.aux_sym_235 j (F + G) := fun s x => by
  have a := hF s x
  have b := hG s x
  simp only at a b ⊢
  rw [map_add, map_add, a, b]; ring
theorem aux_ne_zero_lem_135 {F : T.R} (h : F ≠ 0) : ∃ x, T.ev x F ≠ 0 := by
  by_contra hc
  push Not at hc
  have li := T.ind {F} ((linearIndepOn_singleton_iff aux_sym_4014).2 h)
  exact (linearIndepOn_singleton_iff ℂ).1 li (funext hc)
end

section
variable {T : aux_sym_6157} {D : AuxStruct54} (o : AuxNs895 T D) {K : aux_sym_2962.AuxStruct76 D} (μ : aux_sym_601 K)
def auxDef_1123 (f g : T.R) (b : μ.M) : Prop := ∀ y ∈ D.X, aux_sym_3821 o g y ≠ 0 → AuxNs6391 μ y b (aux_sym_3821 o f y / aux_sym_3821 o g y)
variable {o μ}
theorem eventually_nhds_ne_zero_lem (μ : aux_sym_601 K) {j : ℕ} {G : T.R} (hG : T.aux_sym_235 j G) {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) (h : aux_sym_3821 o G y ≠ 0) :
    ∀ᶠ x in 𝓝[D.X] y, aux_sym_3821 o G x ≠ 0 := by
  obtain ⟨c, hc⟩ := μ.aux_sym_10745 _ (aux_mem_lem_2616 o hG) _ (aux_mem_lem_2616 o aux_lem_18150)
  have ev : ∀ x ∈ D.X, AuxNs6391 μ x c (aux_sym_3821 o G x) := fun x hx => by
    have := hc x hx (by rw [aux_eq_lem_8991]; exact one_ne_zero)
    exact ⟨this.1, by simpa [aux_eq_lem_8991] using this.2⟩
  have m := (ev y hy).aux_decl_130 hy h
  filter_upwards [((μ.hom y hy).2.2.2 _ m.1).2.2.1, self_mem_nhdsWithin] with x hx hX
  intro z
  have p := (ev x hX).mul hX (⟨hx, rfl⟩ : AuxNs6391 μ x c⁻¹ (μ.val x c⁻¹))
  rw [z, zero_mul, mul_inv_cancel₀ ((ev y hy).aux_sym_82 hy h)] at p
  exact one_ne_zero (p.2.symm.trans (AuxNs6391.aux_sym_62 hX).2).symm
theorem aux_ne_zero_lem_750 {j : ℕ} {G : T.R} (hG : T.aux_sym_235 j G) (h : G ≠ 0) : ∃ y ∈ D.X, aux_sym_3821 o G y ≠ 0 := by
  obtain ⟨x, hx⟩ := aux_ne_zero_lem_135 h
  obtain ⟨s, hs⟩ := complex_eq_lem_545 o x
  exact ⟨o.pr x, aux_mem_lem_2167 o x, by rw [hs hG]; exact mul_ne_zero (pow_ne_zero _ s.ne_zero) hx⟩
theorem aux_eq_lem_15182 {j j' : ℕ} {f g f' g' : T.R} (hg : T.aux_sym_235 j g) (hg' : T.aux_sym_235 j' g') (aux_sym_6713 : g * g' ≠ 0)
    (e : f * g' = f' * g) {b b' : μ.M} (hb : auxDef_1123 o μ f g b) (hb' : auxDef_1123 o μ f' g' b') : b = b' := by
  obtain ⟨y, hy, aux_sym_8036⟩ := aux_ne_zero_lem_750 (aux_lem_20664 hg hg') aux_sym_6713
  refine eq_of_eventually_nhds_lem_2 hy ?_
  filter_upwards [eventually_nhds_ne_zero_lem μ (aux_lem_20664 hg hg') hy aux_sym_8036, self_mem_nhdsWithin] with x hx hX
  rw [aux_eq_lem_1122] at hx
  have h1 := left_ne_zero_of_mul hx
  have h2 := right_ne_zero_of_mul hx
  refine ⟨_, hb x hX h1, ?_⟩
  have := hb' x hX h2
  have v : aux_sym_3821 o f' x / aux_sym_3821 o g' x = aux_sym_3821 o f x / aux_sym_3821 o g x := by
    rw [div_eq_div_iff h2 h1, ← aux_eq_lem_1122, ← aux_eq_lem_1122, e]
  rwa [v] at this
theorem aux_exists_lem_15 {j j' : ℕ} {f g : T.R} (hf : T.aux_sym_235 j f) (hg : T.aux_sym_235 j' g) : ∃ b, auxDef_1123 o μ f g b := by
  obtain ⟨b, hb⟩ := μ.aux_sym_10745 _ (aux_mem_lem_2616 o hf) _ (aux_mem_lem_2616 o hg)
  exact ⟨b, fun y hy h => ⟨(hb y hy h).1, eq_div_of_mul_eq h (hb y hy h).2⟩⟩
end

section
variable {T : aux_sym_6157} {D : AuxStruct54} (o : AuxNs895 T D) {K : aux_sym_2962.AuxStruct76 D} (μ : aux_sym_601 K)
def auxDef_2720 (a : T.F) (j : ℕ) (f g : T.R) : Prop := T.aux_sym_235 j f ∧ T.aux_sym_235 j g ∧ g ≠ 0 ∧ T.φ a = T.ι f / T.ι g
theorem aux_ne_zero_lem_440 {g : T.R} (h : g ≠ 0) : T.ι g ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω)).2 h
theorem aux_exists_lem_257 (a : T.F) : ∃ j f g, auxDef_2720 a j f g := by
  obtain ⟨j, f, g, hf, hg, e⟩ := (T.aux_sym_1453 _).1 (RingHom.mem_range_self _ a)
  by_cases aux_sym_6713 : g = 0
  · refine ⟨0, 0, 1, aux_lem_5361 0, aux_lem_18150, one_ne_zero, ?_⟩
    rw [e, aux_sym_6713]; simp
  · exact ⟨j, f, g, hf, hg, aux_sym_6713, e⟩
theorem aux_eq_lem_3379 {a : T.F} {j j' : ℕ} {f g f' g' : T.R} (r : auxDef_2720 a j f g) (r' : auxDef_2720 a j' f' g') :
    f * g' = f' * g := by
  have := r.2.2.2.symm.trans r'.2.2.2
  rw [div_eq_div_iff (aux_ne_zero_lem_440 r.2.2.1) (aux_ne_zero_lem_440 r'.2.2.1), ← map_mul, ← map_mul] at this
  exact IsFractionRing.injective T.R T.Ω this
theorem aux_lem_4012 : auxDef_2720 (1 : T.F) 0 1 1 := ⟨aux_lem_18150, aux_lem_18150, one_ne_zero, by simp⟩
theorem aux_lem_18620 : auxDef_2720 (0 : T.F) 0 0 1 := ⟨aux_lem_5361 0, aux_lem_18150, one_ne_zero, by simp⟩
theorem aux_lem_18984 {a a' : T.F} {j j' : ℕ} {f g f' g' : T.R} (r : auxDef_2720 a j f g) (r' : auxDef_2720 a' j' f' g') :
    auxDef_2720 (a * a') (j + j') (f * f') (g * g') :=
  ⟨aux_lem_20664 r.1 r'.1, aux_lem_20664 r.2.1 r'.2.1, mul_ne_zero r.2.2.1 r'.2.2.1, by
    rw [map_mul, r.2.2.2, r'.2.2.2, map_mul, map_mul, div_mul_div_comm]⟩
theorem aux_lem_12652 {a a' : T.F} {j j' : ℕ} {f g f' g' : T.R} (r : auxDef_2720 a j f g) (r' : auxDef_2720 a' j' f' g') :
    auxDef_2720 (a + a') (j + j') (f * g' + f' * g) (g * g') :=
  ⟨aux_lem_19092 (aux_lem_20664 r.1 r'.2.1) (add_comm j' j ▸ aux_lem_20664 r'.1 r.2.1), aux_lem_20664 r.2.1 r'.2.1,
    mul_ne_zero r.2.2.1 r'.2.2.1, by
    rw [map_add, r.2.2.2, r'.2.2.2, div_add_div _ _ (aux_ne_zero_lem_440 r.2.2.1) (aux_ne_zero_lem_440 r'.2.2.1), map_add, map_mul, map_mul,
      map_mul]; ring⟩
variable {o μ}
theorem aux_lem_30980 {f g f' g' : T.R} {b b' : μ.M} (hb : auxDef_1123 o μ f g b) (hb' : auxDef_1123 o μ f' g' b') :
    auxDef_1123 o μ (f * f') (g * g') (b * b') := fun y hy h => by
  rw [aux_eq_lem_1122] at h
  have := (hb y hy (left_ne_zero_of_mul h)).mul hy (hb' y hy (right_ne_zero_of_mul h))
  rwa [div_mul_div_comm, ← aux_eq_lem_1122, ← aux_eq_lem_1122] at this
theorem aux_lem_14842 {f g f' g' : T.R} {b b' : μ.M} (hb : auxDef_1123 o μ f g b) (hb' : auxDef_1123 o μ f' g' b') :
    auxDef_1123 o μ (f * g' + f' * g) (g * g') (b + b') := fun y hy h => by
  rw [aux_eq_lem_1122] at h
  have h1 := left_ne_zero_of_mul h
  have h2 := right_ne_zero_of_mul h
  have := (hb y hy h1).add hy (hb' y hy h2)
  rw [div_add_div _ _ h1 h2] at this
  rw [aux_eq_lem_5669, aux_eq_lem_1122, aux_eq_lem_1122, aux_eq_lem_1122]
  convert this using 2 <;> ring
theorem aux_lem_28542 : auxDef_1123 o μ 1 1 1 := fun y hy _ => by rw [aux_eq_lem_8991, div_one]; exact AuxNs6391.aux_sym_62 hy
theorem aux_lem_1475 : auxDef_1123 o μ 0 1 0 := fun y hy _ => by
  rw [aux_eq_lem_8991, div_one, show aux_sym_3821 o 0 y = 0 from map_zero _]; exact AuxNs6391.aux_sym_256 hy
variable (o μ)
theorem aux_exists_lem_263 (a : T.F) : ∃ b : μ.M, ∀ j f g, auxDef_2720 a j f g → auxDef_1123 o μ f g b := by
  obtain ⟨j, f, g, r⟩ := aux_exists_lem_257 a
  obtain ⟨b, hb⟩ := aux_exists_lem_15 (o := o) (μ := μ) r.1 r.2.1
  refine ⟨b, fun j' f' g' r' => ?_⟩
  obtain ⟨b', hb'⟩ := aux_exists_lem_15 (o := o) (μ := μ) r'.1 r'.2.1
  rwa [aux_eq_lem_15182 r.2.1 r'.2.1 (mul_ne_zero r.2.2.1 r'.2.2.1) (aux_eq_lem_3379 r r') hb hb']
def auxDef_14084 (a : T.F) : μ.M := (aux_exists_lem_263 o μ a).choose
theorem aux_lem_3433 (a : T.F) {j : ℕ} {f g : T.R} (r : auxDef_2720 a j f g) : auxDef_1123 o μ f g (auxDef_14084 o μ a) :=
  (aux_exists_lem_263 o μ a).choose_spec j f g r
def ringHomDef_147 : T.F →+* μ.M where
  toFun := auxDef_14084 o μ
  map_one' := aux_eq_lem_15182 aux_lem_18150 aux_lem_18150 (by simp) rfl (aux_lem_3433 o μ 1 aux_lem_4012) aux_lem_28542
  map_zero' := aux_eq_lem_15182 aux_lem_18150 aux_lem_18150 (by simp) rfl (aux_lem_3433 o μ 0 aux_lem_18620) aux_lem_1475
  map_mul' a a' := by
    obtain ⟨j, f, g, r⟩ := aux_exists_lem_257 a
    obtain ⟨j', f', g', r'⟩ := aux_exists_lem_257 a'
    have r2 := aux_lem_18984 r r'
    exact aux_eq_lem_15182 r2.2.1 r2.2.1 (mul_ne_zero r2.2.2.1 r2.2.2.1) rfl (aux_lem_3433 o μ _ r2)
      (aux_lem_30980 (aux_lem_3433 o μ a r) (aux_lem_3433 o μ a' r'))
  map_add' a a' := by
    obtain ⟨j, f, g, r⟩ := aux_exists_lem_257 a
    obtain ⟨j', f', g', r'⟩ := aux_exists_lem_257 a'
    have r2 := aux_lem_12652 r r'
    exact aux_eq_lem_15182 r2.2.1 r2.2.1 (mul_ne_zero r2.2.2.1 r2.2.2.1) rfl (aux_lem_3433 o μ _ r2)
      (aux_lem_14842 (aux_lem_3433 o μ a r) (aux_lem_3433 o μ a' r'))
theorem aux_lem_29228 (a : T.F) {j : ℕ} {f g : T.R} (r : auxDef_2720 a j f g) : auxDef_1123 o μ f g (ringHomDef_147 o μ a) :=
  aux_lem_3433 o μ a r
theorem of_complex_lem_99 {x : T.X} {a : T.F} {z : ℂ} (h : Val ⊥ x a z) : AuxNs6391 μ (o.pr x) (ringHomDef_147 o μ a) z := by
  obtain ⟨j, f, -, g, -, hf, hg, hx, e1, e2⟩ := h
  have aux_sym_6713 : g ≠ 0 := fun h => hx (by rw [h, map_zero])
  have r : auxDef_2720 a j f g := ⟨hf, hg, aux_sym_6713, eq_div_of_mul_eq (aux_ne_zero_lem_440 aux_sym_6713) e1⟩
  obtain ⟨s, hs⟩ := complex_eq_lem_545 o x
  have hgy : aux_sym_3821 o g (o.pr x) ≠ 0 := by rw [hs hg]; exact mul_ne_zero (pow_ne_zero _ s.ne_zero) hx
  have := aux_lem_29228 o μ a r _ (aux_mem_lem_2167 o x) hgy
  rw [hs hf, hs hg, mul_div_mul_left _ _ (pow_ne_zero _ s.ne_zero)] at this
  rwa [← eq_div_of_mul_eq hx e2] at this
end

section
variable {T : aux_sym_6157}
theorem sum_prod_mem_of_finset_lem_45 {ι : Type} (s : Finset ι) {j : ι → ℕ} {g : ι → T.R} (h : ∀ i, T.aux_sym_235 (j i) (g i)) :
    T.aux_sym_235 (∑ i ∈ s, j i) (∏ i ∈ s, g i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using aux_lem_18150
  | cons i s m ih => rw [Finset.sum_cons, Finset.prod_cons]; exact aux_lem_20664 (h i) ih
theorem eq_zero_of_lin_indep_complex_lem_3 {ι : Type} [Fintype ι] (z : ι → ℂ) (li : LinearIndependent aux_sym_4014 z) (F : ι → T.R)
    (h : ∀ x, ∑ i, z i * T.ev x (F i) = 0) : ∀ i, F i = 0 := by
  classical
  set V := Submodule.span aux_sym_4014 (Set.range F)
  haveI : FiniteDimensional aux_sym_4014 V := FiniteDimensional.span_of_finite aux_sym_4014 (Set.finite_range F)
  let b := Module.finBasis aux_sym_4014 V
  let e : Fin (Module.finrank aux_sym_4014 V) → T.R := fun k => (b k : T.R)
  have h_step_27203 : Function.Injective e := Subtype.val_injective.comp b.injective
  have h_step_53051 : LinearIndependent aux_sym_4014 e := b.linearIndependent.map' V.subtype V.ker_subtype
  have h_step_47662 : LinearIndependent ℂ ((fun (f : T.R) (x : T.X) => T.ev x f) ∘ e) :=
    (linearIndepOn_range_iff h_step_27203 (fun (f : T.R) (x : T.X) => T.ev x f)).1
      (T.ind (Set.range e) ((linearIndepOn_id_range_iff h_step_27203).2 h_step_53051))
  have mF : ∀ i, F i ∈ V := fun i => Submodule.subset_span ⟨i, rfl⟩
  have hc : ∀ i, F i = ∑ k, (b.repr ⟨F i, mF i⟩ k) • e k := fun i => by
    have := congrArg Subtype.val (b.sum_repr ⟨F i, mF i⟩)
    rw [Submodule.coe_sum] at this
    simpa [e] using this.symm
  have key : ∀ k, ∑ i, b.repr ⟨F i, mF i⟩ k • z i = 0 := by
    refine Fintype.linearIndependent_iff.1 h_step_47662 (fun k => ∑ i, b.repr ⟨F i, mF i⟩ k • z i) (funext fun x => ?_)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Function.comp_apply]
    rw [← h x]
    conv_rhs => enter [2, i]; rw [hc i, map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_mul_assoc, mul_smul_comm]
  intro i
  rw [hc i]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Fintype.linearIndependent_iff.1 li _ (key k) i, zero_smul]
end

section
variable {T : aux_sym_6157} {D : AuxStruct54} (o : AuxNs895 T D) {K : aux_sym_2962.AuxStruct76 D} (μ : aux_sym_601 K)
theorem eq_zero_of_lin_indep_complex_lem_2 (ι : Type) [Fintype ι] (z : ι → ℂ) (a : ι → T.F) (li : LinearIndependent aux_sym_4014 z)
    (h0 : ∑ i, z i • ringHomDef_147 o μ (a i) = 0) : a = 0 := by
  classical
  choose j f g r using fun i => aux_exists_lem_257 (a i)
  set G := ∏ i, g i with h_step_15761
  set F := fun i => f i * ∏ k ∈ Finset.univ.erase i, g k with h_step_29193
  have P0 : ∀ i, ∏ k ∈ Finset.univ.erase i, g k ≠ 0 := fun i => Finset.prod_ne_zero_iff.2 fun k _ => (r k).2.2.1
  have hG : T.aux_sym_235 (∑ k, j k) G := sum_prod_mem_of_finset_lem_45 _ fun k => (r k).2.1
  have aux_sym_4746 : G ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => (r k).2.2.1
  have aux_sym_4399 : ∀ i, auxDef_2720 (a i) (∑ k, j k) (F i) G := fun i =>
    ⟨(Finset.add_sum_erase _ j (Finset.mem_univ i)) ▸ aux_lem_20664 (r i).1 (sum_prod_mem_of_finset_lem_45 _ fun k => (r k).2.1), hG, aux_sym_4746, by
      rw [h_step_15761, ← Finset.mul_prod_erase _ g (Finset.mem_univ i), map_mul, map_mul,
        mul_div_mul_right _ _ (aux_ne_zero_lem_440 (P0 i)), (r i).2.2.2]⟩
  choose e he using fun i => aux_exists_lem_15 (o := o) (μ := μ) (aux_sym_4399 i).1 aux_lem_18150
  have hE : ∀ y ∈ D.X, AuxNs6391 μ y (∑ i, z i • e i) (∑ i, z i * aux_sym_3821 o (F i) y) := fun y hy => by
    have := AuxNs6391.aux_sym_39 hy (fun i => (he i y hy (by rw [aux_eq_lem_8991]; exact one_ne_zero)).smul hy (z i)) Finset.univ
    simpa [aux_eq_lem_8991] using this
  obtain ⟨aux_sym_3129, hy0, aux_sym_8036⟩ := aux_ne_zero_lem_750 hG aux_sym_4746
  have aux_sym_5432 : ∑ i, z i • e i = 0 := by
    refine ((μ.hom aux_sym_3129 hy0).2.2.2 _ (hE aux_sym_3129 hy0).1).2.2.2.2.1 ?_
    filter_upwards [eventually_nhds_ne_zero_lem μ hG hy0 aux_sym_8036, self_mem_nhdsWithin] with y hy hY
    show μ.val y _ = 0
    rw [(hE y hY).2]
    have q := AuxNs6391.aux_sym_39 hY (fun i => (aux_lem_29228 o μ (a i) (aux_sym_4399 i) y hY hy).smul hY (z i)) Finset.univ
    rw [h0] at q
    have q0 : ∑ i, z i * (aux_sym_3821 o (F i) y / aux_sym_3821 o G y) = 0 := q.2.symm.trans (AuxNs6391.aux_sym_256 hY).2
    have : ∑ i, z i * aux_sym_3821 o (F i) y = aux_sym_3821 o G y * ∑ i, z i * (aux_sym_3821 o (F i) y / aux_sym_3821 o G y) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by field_simp
    rw [this, q0, mul_zero]
  have aux_sym_3246 : ∀ x : T.X, ∑ i, z i * T.ev x (F i) = 0 := fun x => by
    obtain ⟨s, hs⟩ := complex_eq_lem_545 o x
    have hX := aux_mem_lem_2167 o x
    have v := (AuxNs6391.aux_sym_256 hX).2.symm.trans ((aux_sym_5432 ▸ hE _ hX).2)
    have e1 : ∑ i, z i * aux_sym_3821 o (F i) (o.pr x) = s.1 ^ (∑ k, j k) * ∑ i, z i * T.ev x (F i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [hs (aux_sym_4399 i).1]; ring
    rw [e1] at v
    exact (mul_eq_zero.1 v.symm).resolve_left (pow_ne_zero _ s.ne_zero)
  have aux_sym_849 := eq_zero_of_lin_indep_complex_lem_3 z li F aux_sym_3246
  funext i
  have aux_sym_1305 : f i = 0 := (mul_eq_zero.1 (aux_sym_849 i)).resolve_right (P0 i)
  have := (r i).2.2.2
  rw [aux_sym_1305, map_zero, zero_div] at this
  exact T.φ.injective (this.trans (map_zero _).symm)
end

section
variable {T : aux_sym_6157} {D : AuxStruct54} (o : AuxNs895 T D) {K : aux_sym_2962.AuxStruct76 D} (μ : aux_sym_601 K)
theorem aux_lem_13621 (g : T.G) : D.AuxNs199 D (o.mat g) := by
  obtain ⟨d, hd⟩ := (o.inj.2 (o.mat g)).1 (Set.mem_range_self g)
  obtain ⟨-, hom, β, -, e1, -, -⟩ := hd
  have u : IsUnit (o.mat g) := (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_left_inverse e1)
  exact ⟨by simpa using Matrix.rank_of_isUnit _ u, rfl, hom⟩
theorem of_alg_hom_complex_lem_6 (g : T.G) {π' : μ.M ≃ₐ[ℂ] μ.M} (hp : μ.AuxNs1905 (o.mat g) π') {j : ℕ} {f G : T.R} (hf : T.aux_sym_235 j f)
    (hG : T.aux_sym_235 j G) {b : μ.M} (hb : auxDef_1123 o μ f G b) : auxDef_1123 o μ (T.ρ g⁻¹ f) (T.ρ g⁻¹ G) (π' b) := by
  intro y hy h
  have hy' : aux_sym_4062 (o.mat g) *ᵥ y ∈ D.X := (P.aux_sym_5026 (aux_lem_13621 o g)).2 y hy
  obtain ⟨s, hs, -⟩ := (o.sc y hy).2 g
  have key : ∀ {j'} {F : T.R}, T.aux_sym_235 j' F → aux_sym_3821 o (T.ρ g⁻¹ F) y * s.1 ^ j' = aux_sym_3821 o F (aux_sym_4062 (o.mat g) *ᵥ y) := by
    intro j' F hF
    have e1 : aux_sym_3821 o (T.ρ g⁻¹ F) y = T.ev (g • o.sec y) F := by
      rw [aux_sym_3821]; have := T.aux_sym_2867 g⁻¹ F (g • o.sec y); rwa [inv_smul_smul] at this
    have e2 := hF s (g • o.sec y)
    simp only at e2
    rw [e1, aux_sym_3821]
    change _ = T.ev (o.sec (AuxNs6498.aux_sym_79 (o.mat g) y)) F
    rw [hs, e2]; ring
  have hG' : aux_sym_3821 o G (aux_sym_4062 (o.mat g) *ᵥ y) ≠ 0 := by
    rw [← key hG]; exact mul_ne_zero h (pow_ne_zero _ s.ne_zero)
  have ev := hb _ hy' hG'
  have m : π' b ∈ μ.O y := ((hp b).2 y hy).1.2 ev.1
  refine ⟨m, ?_⟩
  rw [((hp _).2 y hy).2 m, ev.2, ← key hf, ← key hG, mul_div_mul_right _ _ (pow_ne_zero _ s.ne_zero)]
theorem eq_of_ring_hom_lem_83 (g : T.G) (π : T.F →+* T.F) (hπ : aux_sym_5800 g π) :
    ∃ π', μ.AuxNs1905 (o.mat g) π' ∧ ∀ a, ringHomDef_147 o μ (π a) = π' (ringHomDef_147 o μ a) := by
  obtain ⟨π', hp⟩ := μ.pull _ (P.aux_sym_5026 (aux_lem_13621 o g))
  have pull : μ.AuxNs1905 (o.mat g) π' := fun a => ⟨fun x => by rw [(hp a).1, P.aux_eq_lem_15646], (hp a).2⟩
  refine ⟨π', pull, fun a => ?_⟩
  obtain ⟨j, f, G, r⟩ := aux_exists_lem_257 a
  have can := o.can.1 g⁻¹
  have r' : auxDef_2720 (π a) j (T.ρ g⁻¹ f) (T.ρ g⁻¹ G) := ⟨can.2.1 j f r.1, can.2.1 j G r.2.1,
    (map_ne_zero_iff _ (AlgEquiv.injective _)).2 r.2.2.1, by
      rw [hπ a, r.2.2.2, map_div₀]; simp only [aux_sym_6157.ext, IsFractionRing.ringEquivOfRingEquiv_algebraMap]; rfl⟩
  refine aux_eq_lem_15182 r'.2.1 r'.2.1 (mul_ne_zero r'.2.2.1 r'.2.2.1) rfl (aux_lem_29228 o μ _ r') ?_
  intro y hy h
  have hy' : aux_sym_4062 (o.mat g) *ᵥ y ∈ D.X := (P.aux_sym_5026 (aux_lem_13621 o g)).2 y hy
  obtain ⟨s, hs, -⟩ := (o.sc y hy).2 g
  have key : ∀ {j'} {F : T.R}, T.aux_sym_235 j' F → aux_sym_3821 o (T.ρ g⁻¹ F) y * s.1 ^ j' = aux_sym_3821 o F (aux_sym_4062 (o.mat g) *ᵥ y) := by
    intro j' F hF
    have e1 : aux_sym_3821 o (T.ρ g⁻¹ F) y = T.ev (g • o.sec y) F := by
      rw [aux_sym_3821]; have := T.aux_sym_2867 g⁻¹ F (g • o.sec y); rwa [inv_smul_smul] at this
    have e2 := hF s (g • o.sec y)
    simp only at e2
    rw [e1, aux_sym_3821]
    change _ = T.ev (o.sec (AuxNs6498.aux_sym_79 (o.mat g) y)) F
    rw [hs, e2]; ring
  have hG' : aux_sym_3821 o G (aux_sym_4062 (o.mat g) *ᵥ y) ≠ 0 := by
    rw [← key r.2.1]; exact mul_ne_zero h (pow_ne_zero _ s.ne_zero)
  have ev := aux_lem_29228 o μ a r _ hy' hG'
  have m : π' (ringHomDef_147 o μ a) ∈ μ.O y := ((hp _).2 y hy).1.2 ev.1
  refine ⟨m, ?_⟩
  rw [((hp _).2 y hy).2 m, ev.2, ← key r.1, ← key r.2.1, mul_div_mul_right _ _ (pow_ne_zero _ s.ne_zero)]
end

section
variable {D : AuxStruct54}
theorem aux_eq_lem_12184 (γ δ : aux_sym_5527 D.n) (J : aux_sym_3583 D.n ℝ) : aux_sym_47 (γ * δ) J = aux_sym_47 γ (aux_sym_47 δ J) := by
  have : (γ.1 * δ.1).map (Int.cast : ℤ → ℝ) = γ.1.map (Int.cast : ℤ → ℝ) * δ.1.map (Int.cast : ℤ → ℝ) :=
    Matrix.map_mul (L := γ.1) (M := δ.1) (f := Int.castRingHom ℝ)
  simp only [aux_sym_47, Units.val_mul, this, mulVec_mulVec]
theorem aux_eq_lem_13400 (J : aux_sym_3583 D.n ℝ) : aux_sym_47 (1 : aux_sym_5527 D.n) J = J := by
  simp [aux_sym_47]
def subgroupDef_50 (D : AuxStruct54) : Subgroup (aux_sym_5527 D.n) where
  carrier := {γ | auxDef_4889 D.L D.y₀ γ}
  one_mem' := ⟨fun x => by simp, by ext J; simp [aux_eq_lem_13400]⟩
  mul_mem' := by
    intro γ δ hγ hδ
    refine ⟨fun x => ?_, ?_⟩
    · rw [Units.val_mul, mul_assoc, hδ.1 x, ← mul_assoc, hγ.1, mul_assoc, mulVec_mulVec]
    · have : aux_sym_47 (γ * δ) = aux_sym_47 γ ∘ aux_sym_47 δ := funext fun J => aux_eq_lem_12184 γ δ J
      rw [this, Set.image_comp, hδ.2, hγ.2]
  inv_mem' := by
    intro γ hγ
    have e1 : ∀ J, aux_sym_47 γ⁻¹ (aux_sym_47 γ J) = J := fun J => by rw [← aux_eq_lem_12184, inv_mul_cancel, aux_eq_lem_13400]
    refine ⟨fun x => ?_, ?_⟩
    · have h := hγ.1 (γ⁻¹.1 *ᵥ x)
      rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec] at h
      calc γ⁻¹.1 * ad D.L ℤ x = γ⁻¹.1 * (ad D.L ℤ x * γ.1) * γ⁻¹.1 := by
            rw [mul_assoc _ _ γ⁻¹.1, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
        _ = ad D.L ℤ (γ⁻¹.1 *ᵥ x) * γ⁻¹.1 := by
            rw [← h, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    · conv_lhs => rw [← hγ.2]
      rw [← Set.image_comp]
      exact (congrArg (· '' aux_sym_94 D.L D.y₀) (funext e1)).trans (Set.image_id _)
theorem aux_le_lem_4535 {M : ℕ} : D.aux_sym_5807 M ≤ subgroupDef_50 D := Subgroup.closure_le _ |>.2 fun _ h => h.1
theorem aux_eq_lem_11734 (v : aux_sym_3583 D.n ℤ) : (ad D.L ℤ v).map (Int.cast : ℤ → ℚ) = ad D.L ℚ (fun i => (v i : ℚ)) := by
  ext i j
  simp only [ad, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul,
    Int.cast_id]
theorem aux_eq_lem_3648 (A B : aux_sym_5046 D.n ℤ) : (A * B).map (Int.cast : ℤ → ℚ) = A.map Int.cast * B.map Int.cast :=
  Matrix.map_mul (L := A) (M := B) (f := Int.castRingHom ℚ)
theorem aux_lem_16959 {γ : aux_sym_5527 D.n} (h : auxDef_4889 D.L D.y₀ γ) : D.Hom D (AuxNs6498.aux_sym_3395 γ.1) := by
  refine ⟨fun x => ?_, fun y hy => ?_⟩
  · have hi : ∀ i, AuxNs6498.aux_sym_3395 γ.1 * (D.L.c i).map (Int.cast : ℤ → ℚ) =
        ad D.L ℚ (AuxNs6498.aux_sym_3395 γ.1 *ᵥ Pi.single i 1) * AuxNs6498.aux_sym_3395 γ.1 := fun i => by
      have := congrArg (Matrix.map · (Int.cast : ℤ → ℚ)) (h.1 (Pi.single i 1))
      simp only [aux_eq_lem_3648, aux_eq_lem_11734] at this
      have e1 : (fun k => ((Pi.single i (1 : ℤ) : aux_sym_3583 D.n ℤ) k : ℚ)) = Pi.single i 1 := by
        ext k; simp [Pi.single_apply]
      have e2 : (fun k => ((γ.1 *ᵥ Pi.single i 1) k : ℚ)) = AuxNs6498.aux_sym_3395 γ.1 *ᵥ Pi.single i 1 := by
        ext k; simp [AuxNs6498.aux_sym_3395, mulVec, dotProduct, Pi.single_apply]
      have aux_sym_7858 : ad D.L ℚ (Pi.single i 1) = (D.L.c i).map Int.cast := by
        simp [ad, Pi.single_apply]
      rw [e1, e2, aux_sym_7858] at this
      exact this
    have ex : ad D.L ℚ x = ∑ i, x i • (D.L.c i).map (Int.cast : ℤ → ℚ) := rfl
    have aux_sym_1440 : ∀ w : aux_sym_3583 D.n ℚ, ad D.L ℚ w = ∑ i, w i • (D.L.c i).map (Int.cast : ℤ → ℚ) := fun _ => rfl
    rw [ex, Matrix.mul_sum, aux_sym_1440, Finset.sum_mul]
    simp_rw [Matrix.mul_smul, hi, aux_sym_1440, Finset.sum_mul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [smul_mul_assoc, smul_smul, ← Finset.sum_smul]
    congr 1
    simp [mulVec, dotProduct, Pi.single_apply, mul_comm]
  · have e : (AuxNs6498.aux_sym_3395 γ.1).map (Rat.cast : ℚ → ℝ) *ᵥ y = aux_sym_47 γ y := by
      simp only [aux_sym_47]; congr 1 <;> ext i k <;> simp [AuxNs6498.aux_sym_3395]
    rw [e]
    have : aux_sym_47 γ y ∈ aux_sym_47 γ '' aux_sym_94 D.L D.y₀ := ⟨y, hy, rfl⟩
    rwa [h.2] at this
end

section
variable {T : aux_sym_6157} {D : AuxStruct54} (o : AuxNs895 T D) {K : aux_sym_2962.AuxStruct76 D} (μ : aux_sym_601 K)
theorem aux_exists_lem_444 (g : T.G) : ∃ π, μ.AuxNs1905 (o.mat g) π := by
  obtain ⟨π', hp⟩ := μ.pull _ (P.aux_sym_5026 (aux_lem_13621 o g))
  exact ⟨π', fun a => ⟨fun x => by rw [(hp a).1, P.aux_eq_lem_15646], (hp a).2⟩⟩
theorem aux_eq_lem_15967 {C : D.AuxNs171} {m : T.aux_sym_6412} (hm : Is o 1 C 3 m) {γ : aux_sym_5527 D.n} (hγ : γ ∈ D.aux_sym_5807 3) :
    ∃ g ∈ m.Γ, o.mat g = AuxNs6498.aux_sym_3395 γ.1 := by
  have ha : γ ∈ subgroupDef_50 D := aux_le_lem_4535 hγ
  have hb : γ⁻¹ ∈ subgroupDef_50 D := (subgroupDef_50 D).inv_mem ha
  have hk : AuxNs6498.aux_sym_10430 D D 1 (AuxNs6498.aux_sym_3395 γ.1) := by
    refine ⟨one_pos, aux_lem_16959 ha, AuxNs6498.aux_sym_3395 γ⁻¹.1, aux_lem_16959 hb, ?_, ?_, fun i j => ⟨?_, ?_⟩⟩
    · rw [AuxNs6498.aux_sym_3395, AuxNs6498.aux_sym_3395, ← aux_eq_lem_3648, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      exact Matrix.map_one _ Int.cast_zero Int.cast_one
    · rw [AuxNs6498.aux_sym_3395, AuxNs6498.aux_sym_3395, ← aux_eq_lem_3648, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      exact Matrix.map_one _ Int.cast_zero Int.cast_one
    · simp [AuxNs6498.aux_sym_3395]
    · simp [AuxNs6498.aux_sym_3395]
  obtain ⟨g, hg⟩ := (o.inj.2 _).2 ⟨1, hk⟩
  exact ⟨g, (hm.aux_sym_5807 g).2 ⟨γ, hγ, by rw [one_mul, mul_one, hg]⟩, hg⟩
theorem aux_lem_31282 {d : ℕ} {f : T.R} (h : T.aux_sym_235 d f) (j : ℕ) : T.aux_sym_235 (d * j) (f ^ j) := by
  induction j with
  | zero => simpa using aux_lem_18150
  | succ j ih => rw [pow_succ, Nat.mul_succ]; exact aux_lem_20664 ih h
theorem submodule_complex_ne_zero_lem_2 {C : D.AuxNs171} {m : T.aux_sym_6412} (hm : Is o 1 C 3 m) (x : T.X) (a : μ.M) (ha : a ∈ μ.O (o.pr x))
    (hinv : ∀ γ ∈ m.Γ, ∀ π, μ.AuxNs1905 (o.mat γ) π → π a = a) :
    ∃ g ∈ Submodule.span ℂ (ringHomDef_147 o μ '' {f | ∃ z, Val m.Γ x f z}), μ.val (o.pr x) g ≠ 0 ∧
      a * g ∈ Submodule.span ℂ (ringHomDef_147 o μ '' {f | ∃ z, Val m.Γ x f z}) := by
  classical
  have hy := aux_mem_lem_2167 o x
  have hfix : ∀ γ ∈ D.aux_sym_5807 3, ∀ x' ∈ D.X, a ∈ μ.O x' → a ∈ μ.O (aux_sym_47 γ x') →
      μ.val (aux_sym_47 γ x') a = μ.val x' a := by
    intro γ hγ x' hx' h1 h2
    obtain ⟨g, hg, h_step_47478⟩ := aux_eq_lem_15967 o hm hγ
    obtain ⟨π, hp⟩ := aux_exists_lem_444 o μ g
    have e : aux_sym_4062 (o.mat g) *ᵥ x' = aux_sym_47 γ x' := by
      rw [h_step_47478]; simp only [aux_sym_47]; congr 1 <;> ext i k <;> simp [aux_sym_4062, AuxNs6498.aux_sym_3395]
    have fa := hinv g hg π hp
    have m1 : π a ∈ μ.O x' := ((hp a).2 x' hx').1.2 (e ▸ h2)
    rw [← e, ← ((hp a).2 x' hx').2 m1, fa]
  obtain ⟨j, f, g, hf, hg, gy, aux_sym_1515⟩ := μ.aux_sym_7649 3 T.k (by norm_num) (by norm_num) T.kpos _ hy a ha hfix
  obtain ⟨l, c, F, hF, h_step_20863⟩ := (o.aux_sym_4243 3 j f (by norm_num)).1 hf
  obtain ⟨l', c', G, hG, h_step_47354⟩ := (o.aux_sym_4243 3 j g (by norm_num)).1 hg
  have aux_sym_9541 : ∀ {H : T.R}, (∀ a', ∀ γ ∈ D.aux_sym_5807 3, o.mat a' = AuxNs6498.aux_sym_3395 γ.1 → T.ρ a' H = H) → H ∈ T.aux_sym_35 m.Γ :=
    fun h g' hg' => by
      obtain ⟨γ, hγ, e⟩ := (hm.aux_sym_5807 g').1 hg'
      exact h g' γ hγ (by rw [one_mul, mul_one] at e; exact e)
  obtain ⟨h_step_15108, h_step_18868⟩ : ∃ i, T.ev x (m.z i) ≠ 0 := by
    obtain ⟨⟨c0, hc0, hsupp⟩, -⟩ := (m.aux_sym_8060 fun i => T.ev x (m.z i)).1 ⟨x, rfl⟩
    have h_step_10996 : c0 ≠ 0 := by
      rintro rfl
      have := m.aux_sym_9719.2 0 hc0
      simp at this
      exact (ne_of_lt m.aux_sym_9719.1) this
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 h_step_10996
    exact ⟨i, hsupp i hi⟩
  have aux_sym_5944 : T.aux_sym_235 j (m.z h_step_15108 ^ j) := by simpa using aux_lem_31282 (m.aux_sym_7014 h_step_15108) j
  have h_step_45342 : m.z h_step_15108 ∈ T.aux_sym_35 m.Γ := (m.full _).2 (Algebra.subset_adjoin ⟨h_step_15108, rfl⟩)
  have h_step_38934 : m.z h_step_15108 ^ j ∈ T.aux_sym_35 m.Γ := fun g' hg' => by rw [map_pow, h_step_45342 g' hg']
  have aux_sym_4833 : T.ev x (m.z h_step_15108 ^ j) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ h_step_18868
  have aux_sym_8455 : m.z h_step_15108 ^ j ≠ 0 := fun h => aux_sym_4833 (by rw [h, map_zero])
  have h_step_32416 : ∀ H, T.aux_sym_235 j H → H ∈ T.aux_sym_35 m.Γ → ∃ b : T.F,
      Val m.Γ x b (T.ev x H / T.ev x (m.z h_step_15108 ^ j)) ∧ auxDef_2720 b j H (m.z h_step_15108 ^ j) := fun H hH h_step_13707 => by
    obtain ⟨b, hb⟩ := (T.aux_sym_1453 _).2 ⟨j, H, m.z h_step_15108 ^ j, hH, aux_sym_5944, rfl⟩
    exact ⟨b, ⟨j, H, h_step_13707, m.z h_step_15108 ^ j, h_step_38934, hH, aux_sym_5944, aux_sym_4833, by rw [hb]; exact div_mul_cancel₀ _ (aux_ne_zero_lem_440 aux_sym_8455),
      div_mul_cancel₀ _ aux_sym_4833⟩, hH, aux_sym_5944, aux_sym_8455, hb⟩
  choose aux_sym_6110 hbF using fun i => h_step_32416 (F i) (hF i).1 (aux_sym_9541 (hF i).2)
  choose bG hbG using fun i => h_step_32416 (G i) (hG i).1 (aux_sym_9541 (hG i).2)
  have h_step_5151 : ∀ b, (∃ z, Val m.Γ x b z) →
      ringHomDef_147 o μ b ∈ Submodule.span ℂ (ringHomDef_147 o μ '' {f | ∃ z, Val m.Γ x f z}) :=
    fun b h => Submodule.subset_span ⟨b, h, rfl⟩
  have aux_sym_3946 := Submodule.sum_mem (Submodule.span ℂ (ringHomDef_147 o μ '' {f | ∃ z, Val m.Γ x f z}))
    (t := Finset.univ) (f := fun i => c' i • ringHomDef_147 o μ (bG i)) fun i _ => Submodule.smul_mem _ _ (h_step_5151 _ ⟨_, (hbG i).1⟩)
  have aux_sym_5059 := Submodule.sum_mem (Submodule.span ℂ (ringHomDef_147 o μ '' {f | ∃ z, Val m.Γ x f z}))
    (t := Finset.univ) (f := fun i => c i • ringHomDef_147 o μ (aux_sym_6110 i)) fun i _ => Submodule.smul_mem _ _ (h_step_5151 _ ⟨_, (hbF i).1⟩)
  have aux_sym_1812 : ∀ x' ∈ D.X, aux_sym_3821 o (m.z h_step_15108 ^ j) x' ≠ 0 →
      AuxNs6391 μ x' (∑ i, c' i • ringHomDef_147 o μ (bG i)) (g x' / aux_sym_3821 o (m.z h_step_15108 ^ j) x') := fun x' hx' hz => by
    have := AuxNs6391.aux_sym_39 hx' (fun i => (aux_lem_29228 o μ _ (hbG i).2 x' hx' hz).smul hx' (c' i)) Finset.univ
    rw [h_step_47354 x' hx', Finset.sum_div]
    have e : ∑ i, c' i * T.ev (o.sec x') (G i) / aux_sym_3821 o (m.z h_step_15108 ^ j) x' =
        ∑ i, c' i * (aux_sym_3821 o (G i) x' / aux_sym_3821 o (m.z h_step_15108 ^ j) x') :=
      Finset.sum_congr rfl fun i _ => mul_div_assoc _ _ _
    rw [e]; exact this
  have aux_sym_5003 : ∀ x' ∈ D.X, aux_sym_3821 o (m.z h_step_15108 ^ j) x' ≠ 0 →
      AuxNs6391 μ x' (∑ i, c i • ringHomDef_147 o μ (aux_sym_6110 i)) (f x' / aux_sym_3821 o (m.z h_step_15108 ^ j) x') := fun x' hx' hz => by
    have := AuxNs6391.aux_sym_39 hx' (fun i => (aux_lem_29228 o μ _ (hbF i).2 x' hx' hz).smul hx' (c i)) Finset.univ
    rw [h_step_20863 x' hx', Finset.sum_div]
    have e : ∑ i, c i * T.ev (o.sec x') (F i) / aux_sym_3821 o (m.z h_step_15108 ^ j) x' =
        ∑ i, c i * (aux_sym_3821 o (F i) x' / aux_sym_3821 o (m.z h_step_15108 ^ j) x') :=
      Finset.sum_congr rfl fun i _ => mul_div_assoc _ _ _
    rw [e]; exact this
  have aux_sym_3897 : aux_sym_3821 o (m.z h_step_15108 ^ j) (o.pr x) ≠ 0 := by
    obtain ⟨s, hs⟩ := complex_eq_lem_545 o x
    rw [hs aux_sym_5944]; exact mul_ne_zero (pow_ne_zero _ s.ne_zero) aux_sym_4833
  have e : a * ∑ i, c' i • ringHomDef_147 o μ (bG i) = ∑ i, c i • ringHomDef_147 o μ (aux_sym_6110 i) := by
    refine eq_of_eventually_nhds_lem_2 hy ?_
    filter_upwards [eventually_nhds_ne_zero_lem μ aux_sym_5944 hy aux_sym_3897, self_mem_nhdsWithin, ((μ.hom _ hy).2.2.2 a ha).2.2.1] with x' hz hX h_step_51493
    refine ⟨_, AuxNs6391.mul hX (⟨h_step_51493, rfl⟩ : AuxNs6391 μ x' a (μ.val x' a)) (aux_sym_1812 x' hX hz), ?_⟩
    convert aux_sym_5003 x' hX hz using 1
    rw [← aux_sym_1515 x' hX h_step_51493, mul_div_assoc]
  exact ⟨_, aux_sym_3946, by rw [(aux_sym_1812 _ hy aux_sym_3897).2]; exact div_ne_zero gy aux_sym_3897, e ▸ aux_sym_5059⟩
end

section
variable {T : aux_sym_6157} {D : AuxStruct54} (o : AuxNs895 T D) {K : aux_sym_2962.AuxStruct76 D} (μ : aux_sym_601 K)
theorem aux_eq_lem_9585 {γ : aux_sym_5527 D.n} (ha : γ ∈ subgroupDef_50 D) : ∃ g, o.mat g = AuxNs6498.aux_sym_3395 γ.1 := by
  have hb : γ⁻¹ ∈ subgroupDef_50 D := (subgroupDef_50 D).inv_mem ha
  have hk : AuxNs6498.aux_sym_10430 D D 1 (AuxNs6498.aux_sym_3395 γ.1) := by
    refine ⟨one_pos, aux_lem_16959 ha, AuxNs6498.aux_sym_3395 γ⁻¹.1, aux_lem_16959 hb, ?_, ?_, fun i j => ⟨?_, ?_⟩⟩
    · rw [AuxNs6498.aux_sym_3395, AuxNs6498.aux_sym_3395, ← aux_eq_lem_3648, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      exact Matrix.map_one _ Int.cast_zero Int.cast_one
    · rw [AuxNs6498.aux_sym_3395, AuxNs6498.aux_sym_3395, ← aux_eq_lem_3648, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      exact Matrix.map_one _ Int.cast_zero Int.cast_one
    · simp [AuxNs6498.aux_sym_3395]
    · simp [AuxNs6498.aux_sym_3395]
  exact (o.inj.2 _).2 ⟨1, hk⟩
theorem alg_hom_complex_eq_lem_25 (q : aux_sym_4014) : ∃ e : T.F, auxDef_2720 e 0 (algebraMap aux_sym_4014 T.R q) 1 ∧ ringHomDef_147 o μ e = algebraMap ℂ μ.M (q : ℂ) := by
  have hq : T.aux_sym_235 0 (algebraMap aux_sym_4014 T.R q) := fun s x => by simp
  obtain ⟨e, he⟩ := (T.aux_sym_1453 _).2 ⟨0, algebraMap aux_sym_4014 T.R q, 1, hq, aux_lem_18150, rfl⟩
  have r : auxDef_2720 e 0 (algebraMap aux_sym_4014 T.R q) 1 := ⟨hq, aux_lem_18150, one_ne_zero, he⟩
  refine ⟨e, r, aux_eq_lem_15182 aux_lem_18150 aux_lem_18150 (by simp) rfl (aux_lem_29228 o μ e r) fun y hy _ => ?_⟩
  rw [aux_eq_lem_8991, div_one]
  have : aux_sym_3821 o (algebraMap aux_sym_4014 T.R q) y = (q : ℂ) := by simp [aux_sym_3821]
  rw [this]; exact AuxNs6391.const hy _
theorem aux_lt_lem_1326 (a : T.F) : ∃ N, 0 < N ∧ 3 ∣ N ∧ ∀ γ ∈ D.aux_sym_5807 N, ∀ x' ∈ D.X, ringHomDef_147 o μ a ∈ μ.O x' →
    ringHomDef_147 o μ a ∈ μ.O (aux_sym_47 γ x') → μ.val (aux_sym_47 γ x') (ringHomDef_147 o μ a) = μ.val x' (ringHomDef_147 o μ a) := by
  obtain ⟨j, F, G, r⟩ := aux_exists_lem_257 a
  obtain ⟨A1, hA1, h1⟩ := T.aux_sym_10587 F
  obtain ⟨A2, hA2, h2⟩ := T.aux_sym_10587 G
  obtain ⟨M, hM, hM'⟩ := (o.op _).1 ((T.up A1 hA1).2.1 A2 hA2)
  refine ⟨3 * M, by omega, dvd_mul_right 3 M, fun γ hγ x' hx' h_step_48525 _ => ?_⟩
  have h_step_1332 : γ ∈ D.aux_sym_5807 M := by
    unfold AuxStruct54.aux_sym_5807 at hγ ⊢
    refine Subgroup.closure_mono ?_ hγ
    rintro δ ⟨h1, h2⟩
    exact ⟨h1, fun i k => dvd_trans (Int.natCast_dvd_natCast.2 (dvd_mul_left M 3)) (h2 i k)⟩
  obtain ⟨g, hg⟩ := aux_eq_lem_9585 o (aux_le_lem_4535 hγ)
  have aux_sym_1756 : g ∈ A1 ⊓ A2 := hM' g γ h_step_1332 hg
  have h_step_43648 : g⁻¹ ∈ A1 ⊓ A2 := inv_mem aux_sym_1756
  obtain ⟨π', hp⟩ := aux_exists_lem_444 o μ g
  have q := of_alg_hom_complex_lem_6 o μ g hp r.1 r.2.1 (aux_lem_29228 o μ a r)
  rw [h1 _ h_step_43648.1, h2 _ h_step_43648.2] at q
  have fix : π' (ringHomDef_147 o μ a) = ringHomDef_147 o μ a :=
    aux_eq_lem_15182 r.2.1 r.2.1 (mul_ne_zero r.2.2.1 r.2.2.1) rfl q (aux_lem_29228 o μ a r)
  have e : aux_sym_4062 (o.mat g) *ᵥ x' = aux_sym_47 γ x' := by
    rw [hg]; simp only [aux_sym_47]; congr 1 <;> ext i k <;> simp [aux_sym_4062, AuxNs6498.aux_sym_3395]
  have m1 : π' (ringHomDef_147 o μ a) ∈ μ.O x' := fix.symm ▸ h_step_48525
  rw [← e, ← ((hp _).2 x' hx').2 m1, fix]
theorem lin_indep_complex_eq_lem_3 {ι : Type} [Fintype ι] (u : ι → ℂ) : ∃ (r : ℕ) (w : Fin r → ℂ) (cf : ι → Fin r → aux_sym_4014),
    LinearIndependent aux_sym_4014 w ∧ ∀ i, u i = ∑ k, (cf i k : ℂ) * w k := by
  classical
  set V := Submodule.span aux_sym_4014 (Set.range u)
  haveI : FiniteDimensional aux_sym_4014 V := FiniteDimensional.span_of_finite aux_sym_4014 (Set.finite_range u)
  let b := Module.finBasis aux_sym_4014 V
  refine ⟨_, fun k => (b k : ℂ), fun i k => b.repr ⟨u i, Submodule.subset_span ⟨i, rfl⟩⟩ k,
    b.linearIndependent.map' V.subtype V.ker_subtype, fun i => ?_⟩
  have := congrArg Subtype.val (b.sum_repr ⟨u i, Submodule.subset_span ⟨i, rfl⟩⟩)
  rw [Submodule.coe_sum] at this
  simp only [Submodule.coe_smul, Algebra.smul_def, IntermediateField.algebraMap_apply] at this
  exact this.symm
theorem sum_eq_lem_260 {R ι κ : Type} [CommRing R] [Fintype ι] [Fintype κ] (W : κ → R) (aux_sym_9049 : ι → κ → R) (B : ι → R) (P : R) :
    ∑ k, W k * (P * ∑ i, aux_sym_9049 i k * B i) = P * ∑ i, (∑ k, aux_sym_9049 i k * W k) * B i := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
theorem sum_mem_of_finset_lem_46 {ι : Type} (s : Finset ι) {j : ℕ} {h : ι → T.R} (hh : ∀ i, T.aux_sym_235 j (h i)) : T.aux_sym_235 j (∑ i ∈ s, h i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using aux_lem_5361 j
  | cons i s m ih => rw [Finset.sum_cons]; exact aux_lem_19092 (hh i) ih
theorem sum_eq_lem_94 {ι : Type} [Fintype ι] {F : Type} [Field F] (u v : ι → F) (Z : F) :
    ∑ i, u i * (v i / Z) = (∑ i, u i * v i) / Z := by
  rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => (mul_div_assoc _ _ _).symm
theorem of_complex_lem_777 {C : D.AuxNs171} {m : T.aux_sym_6412} (hm : Is o 1 C 3 m) {x : T.X} {a : T.F} {z : ℂ}
    (h : AuxNs6391 μ (o.pr x) (ringHomDef_147 o μ a) z) : Val ⊥ x a z := by
  classical
  have hy := aux_mem_lem_2167 o x
  obtain ⟨N, hN, h3, hfix⟩ := aux_lt_lem_1326 o μ a
  obtain ⟨j, f, g, hf, hg, gy, aux_sym_1515⟩ := μ.aux_sym_7649 N T.k hN h3 T.kpos _ hy _ h.1 hfix
  obtain ⟨l, c, F, hF, h_step_20863⟩ := (o.aux_sym_4243 N j f hN).1 hf
  obtain ⟨l', c', G, hG, h_step_47354⟩ := (o.aux_sym_4243 N j g hN).1 hg
  obtain ⟨h_step_15108, h_step_18868⟩ : ∃ i, T.ev x (m.z i) ≠ 0 := by
    obtain ⟨⟨c0, hc0, hsupp⟩, -⟩ := (m.aux_sym_8060 fun i => T.ev x (m.z i)).1 ⟨x, rfl⟩
    have h_step_10996 : c0 ≠ 0 := by
      rintro rfl
      have := m.aux_sym_9719.2 0 hc0
      simp at this
      exact (ne_of_lt m.aux_sym_9719.1) this
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 h_step_10996
    exact ⟨i, hsupp i hi⟩
  have aux_sym_5944 : T.aux_sym_235 j (m.z h_step_15108 ^ j) := by simpa using aux_lem_31282 (m.aux_sym_7014 h_step_15108) j
  have aux_sym_4833 : T.ev x (m.z h_step_15108 ^ j) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ h_step_18868
  have aux_sym_8455 : m.z h_step_15108 ^ j ≠ 0 := fun h => aux_sym_4833 (by rw [h, map_zero])
  have h_step_32416 : ∀ H, T.aux_sym_235 j H → ∃ b : T.F, auxDef_2720 b j H (m.z h_step_15108 ^ j) := fun H hH => by
    obtain ⟨b, hb⟩ := (T.aux_sym_1453 _).2 ⟨j, H, m.z h_step_15108 ^ j, hH, aux_sym_5944, rfl⟩
    exact ⟨b, hH, aux_sym_5944, aux_sym_8455, hb⟩
  choose aux_sym_6110 hbF using fun i => h_step_32416 (F i) (hF i).1
  choose bG hbG using fun i => h_step_32416 (G i) (hG i).1
  have aux_sym_1812 : ∀ x' ∈ D.X, aux_sym_3821 o (m.z h_step_15108 ^ j) x' ≠ 0 →
      AuxNs6391 μ x' (∑ i, c' i • ringHomDef_147 o μ (bG i)) (g x' / aux_sym_3821 o (m.z h_step_15108 ^ j) x') := fun x' hx' hz => by
    have := AuxNs6391.aux_sym_39 hx' (fun i => (aux_lem_29228 o μ _ (hbG i) x' hx' hz).smul hx' (c' i)) Finset.univ
    rw [h_step_47354 x' hx', ← sum_eq_lem_94]; exact this
  have aux_sym_5003 : ∀ x' ∈ D.X, aux_sym_3821 o (m.z h_step_15108 ^ j) x' ≠ 0 →
      AuxNs6391 μ x' (∑ i, c i • ringHomDef_147 o μ (aux_sym_6110 i)) (f x' / aux_sym_3821 o (m.z h_step_15108 ^ j) x') := fun x' hx' hz => by
    have := AuxNs6391.aux_sym_39 hx' (fun i => (aux_lem_29228 o μ _ (hbF i) x' hx' hz).smul hx' (c i)) Finset.univ
    rw [h_step_20863 x' hx', ← sum_eq_lem_94]; exact this
  obtain ⟨s, hs⟩ := complex_eq_lem_545 o x
  have aux_sym_3897 : aux_sym_3821 o (m.z h_step_15108 ^ j) (o.pr x) ≠ 0 := by
    rw [hs aux_sym_5944]; exact mul_ne_zero (pow_ne_zero _ s.ne_zero) aux_sym_4833
  have aux_sym_7666 : ringHomDef_147 o μ a * ∑ i, c' i • ringHomDef_147 o μ (bG i) = ∑ i, c i • ringHomDef_147 o μ (aux_sym_6110 i) := by
    refine eq_of_eventually_nhds_lem_2 hy ?_
    filter_upwards [eventually_nhds_ne_zero_lem μ aux_sym_5944 hy aux_sym_3897, self_mem_nhdsWithin, ((μ.hom _ hy).2.2.2 _ h.1).2.2.1] with x' hz hX h_step_51493
    refine ⟨_, AuxNs6391.mul hX (⟨h_step_51493, rfl⟩ : AuxNs6391 μ x' (ringHomDef_147 o μ a) (μ.val x' (ringHomDef_147 o μ a))) (aux_sym_1812 x' hX hz), ?_⟩
    convert aux_sym_5003 x' hX hz using 1
    rw [← aux_sym_1515 x' hX h_step_51493, mul_div_assoc]
  obtain ⟨r, w, cf, h_step_4895, hu⟩ := lin_indep_complex_eq_lem_3 (Sum.elim c c')
  choose aux_sym_4538 aux_sym_7728 using fun q : aux_sym_4014 => alg_hom_complex_eq_lem_25 o μ q
  have h_step_51573 : ∀ k, a * ∑ i, aux_sym_4538 (cf (Sum.inr i) k) * bG i - ∑ i, aux_sym_4538 (cf (Sum.inl i) k) * aux_sym_6110 i = 0 := by
    have := eq_zero_of_lin_indep_complex_lem_2 o μ (Fin r) w (fun k => a * ∑ i, aux_sym_4538 (cf (Sum.inr i) k) * bG i - ∑ i, aux_sym_4538 (cf (Sum.inl i) k) * aux_sym_6110 i)
      h_step_4895 ?_
    · exact fun k => congrFun this k
    · simp only [Algebra.smul_def, map_sub, map_mul, map_sum, fun q => (aux_sym_7728 q).2, mul_sub, Finset.sum_sub_distrib] at aux_sym_7666 ⊢
      have s1 := sum_eq_lem_260 (fun k => algebraMap ℂ μ.M (w k)) (fun i k => algebraMap ℂ μ.M (cf (Sum.inr i) k : ℂ))
        (fun i => ringHomDef_147 o μ (bG i)) (ringHomDef_147 o μ a)
      have s2 := sum_eq_lem_260 (fun k => algebraMap ℂ μ.M (w k)) (fun i k => algebraMap ℂ μ.M (cf (Sum.inl i) k : ℂ))
        (fun i => ringHomDef_147 o μ (aux_sym_6110 i)) 1
      simp only [one_mul] at s2
      rw [s1, s2, sub_eq_zero]
      have hc' : ∀ i, algebraMap ℂ μ.M (c' i) =
          ∑ k, algebraMap ℂ μ.M (cf (Sum.inr i) k : ℂ) * algebraMap ℂ μ.M (w k) := fun i => by
        rw [show c' i = (Sum.elim c c') (Sum.inr i) from rfl, hu (Sum.inr i), map_sum]
        simp only [map_mul]
      have hc : ∀ i, algebraMap ℂ μ.M (c i) =
          ∑ k, algebraMap ℂ μ.M (cf (Sum.inl i) k : ℂ) * algebraMap ℂ μ.M (w k) := fun i => by
        rw [show c i = (Sum.elim c c') (Sum.inl i) from rfl, hu (Sum.inl i), map_sum]
        simp only [map_mul]
      simp only [hc, hc'] at aux_sym_7666
      exact aux_sym_7666
  have h_step_31294 : ∃ k, ∑ i, (cf (Sum.inr i) k : ℂ) * aux_sym_3821 o (G i) (o.pr x) ≠ 0 := by
    by_contra hc
    push Not at hc
    apply gy
    rw [h_step_47354 _ hy]
    have e : ∀ i, c' i = ∑ k, (cf (Sum.inr i) k : ℂ) * w k := fun i => hu (Sum.inr i)
    simp only [e, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    calc ∑ i, (cf (Sum.inr i) k : ℂ) * w k * T.ev (o.sec (o.pr x)) (G i)
        = w k * ∑ i, (cf (Sum.inr i) k : ℂ) * aux_sym_3821 o (G i) (o.pr x) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [aux_sym_3821]; ring
      _ = 0 := by rw [hc k, mul_zero]
  obtain ⟨k, hk⟩ := h_step_31294
  have aux_sym_7769 : ∀ q : aux_sym_4014, T.aux_sym_235 0 (algebraMap aux_sym_4014 T.R q) := fun q s x => by simp
  have hg' : T.aux_sym_235 j (∑ i, algebraMap aux_sym_4014 T.R (cf (Sum.inr i) k) * G i) :=
    sum_mem_of_finset_lem_46 _ fun i => zero_add j ▸ aux_lem_20664 (aux_sym_7769 _) (hG i).1
  have hf' : T.aux_sym_235 j (∑ i, algebraMap aux_sym_4014 T.R (cf (Sum.inl i) k) * F i) :=
    sum_mem_of_finset_lem_46 _ fun i => zero_add j ▸ aux_lem_20664 (aux_sym_7769 _) (hF i).1
  have h_step_42013 : ∀ {ι' : Type} [Fintype ι'] (q : ι' → aux_sym_4014) (H : ι' → T.R) (y' : aux_sym_3583 D.n ℝ),
      aux_sym_3821 o (∑ i, algebraMap aux_sym_4014 T.R (q i) * H i) y' = ∑ i, (q i : ℂ) * aux_sym_3821 o (H i) y' := by
    intro ι' _ q H y'; simp [aux_sym_3821, map_sum, map_mul]
  have HE : ∀ q, T.φ (aux_sym_4538 q) = T.ι (algebraMap aux_sym_4014 T.R q) := fun q => by rw [(aux_sym_7728 q).1.2.2.2, map_one, div_one]
  have aux_sym_5923 : auxDef_2720 (∑ i, aux_sym_4538 (cf (Sum.inr i) k) * bG i) j (∑ i, algebraMap aux_sym_4014 T.R (cf (Sum.inr i) k) * G i) (m.z h_step_15108 ^ j) :=
    ⟨hg', aux_sym_5944, aux_sym_8455, by simp only [map_sum, map_mul, HE, fun i => (hbG i).2.2.2]; rw [sum_eq_lem_94]⟩
  have aux_sym_8801 : auxDef_2720 (∑ i, aux_sym_4538 (cf (Sum.inl i) k) * aux_sym_6110 i) j (∑ i, algebraMap aux_sym_4014 T.R (cf (Sum.inl i) k) * F i) (m.z h_step_15108 ^ j) :=
    ⟨hf', aux_sym_5944, aux_sym_8455, by simp only [map_sum, map_mul, HE, fun i => (hbF i).2.2.2]; rw [sum_eq_lem_94]⟩
  have h_step_52413 := sub_eq_zero.1 (h_step_51573 k)
  have aux_sym_5889 : T.ev x (∑ i, algebraMap aux_sym_4014 T.R (cf (Sum.inr i) k) * G i) ≠ 0 := fun h0 => hk (by
    rw [← h_step_42013, hs hg', h0, mul_zero])
  have aux_sym_10896 := congrArg T.φ h_step_52413
  rw [map_mul, aux_sym_8801.2.2.2, aux_sym_5923.2.2.2] at aux_sym_10896
  have h_step_34858 := aux_ne_zero_lem_440 aux_sym_8455
  have v1 := aux_lem_29228 o μ _ aux_sym_5923 _ hy aux_sym_3897
  have v2 := aux_lem_29228 o μ _ aux_sym_8801 _ hy aux_sym_3897
  rw [← h_step_52413, map_mul] at v2
  have v3 := (h.mul hy v1).2.symm.trans v2.2
  rw [hs hg', hs hf', hs aux_sym_5944, mul_div_mul_left _ _ (pow_ne_zero _ s.ne_zero),
    mul_div_mul_left _ _ (pow_ne_zero _ s.ne_zero), ← mul_div_assoc, div_left_inj' (by simpa using aux_sym_4833)] at v3
  refine ⟨j, _, fun g' h_step_55590 => ?_, _, fun g' h_step_55590 => ?_, hf', hg', aux_sym_5889, ?_, v3⟩
  · rw [Subgroup.mem_bot] at h_step_55590; subst h_step_55590; simp
  · rw [Subgroup.mem_bot] at h_step_55590; subst h_step_55590; simp
  · rw [← mul_div_assoc, div_left_inj' h_step_34858] at aux_sym_10896
    exact aux_sym_10896
end

theorem of_ring_hom_lem_36
    (co : ∀ {T : aux_sym_6157} {D : AuxStruct54} (o : AuxNs895 T D) (C : D.AuxNs171) (m : T.aux_sym_6412), Is o 1 C 3 m → ∀ (K : aux_sym_2962.AuxStruct76 D) (μ : aux_sym_601 K)
      (ψ : T.F →+* μ.M), (∀ x a z, Val ⊥ x a z → ψ a ∈ μ.O (o.pr x) ∧ μ.val (o.pr x) (ψ a) = z) → ∀ n (a : AuxStruct245 m n),
        ∃ c : AuxNs165 μ n, (∀ b, ψ (a.t b) = c.t b ∧ ∀ f, ψ (a.d b f) = c.δ b (ψ f)) ∧ ∀ x, a.AuxStruct101 x → c.aux_sym_8954 (o.pr x))
    (cm : ∀ {T : aux_sym_6157} {D : AuxStruct54} (o : AuxNs895 T D) (C : D.AuxNs171) (m : T.aux_sym_6412), Is o 1 C 3 m → ∀ x, D.aux_sym_3590 (o.pr x) → aux_sym_9507 x) :
    auxDef_7493 := by
  intro T D o C m hm K μ
  exact ⟨ringHomDef_147 o μ, ⟨fun x a z => ⟨fun h => of_complex_lem_99 o μ h, fun h => of_complex_lem_777 o μ hm h⟩,
    fun ι _ z a li h0 => eq_zero_of_lin_indep_complex_lem_2 o μ ι z a li h0, fun g π hπ => eq_of_ring_hom_lem_83 o μ g π hπ,
    fun x a ha hinv => submodule_complex_ne_zero_lem_2 o μ hm x a ha hinv, fun n a => co o C m hm K μ _ (fun x a z h => of_complex_lem_99 o μ h) n a,
    fun x h => cm o C m hm x h, aux_eq_lem_4734 hm⟩⟩

theorem aux_lem_22945 (wz : aux_sym_2902.auxDef_628) (aux_sym_1524 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (aux_sym_1033 : F.auxDef_6035) (aux_sym_9575 : F.AuxNs4347) : auxDef_7493 :=
  of_ring_hom_lem_36 (fun _ _ _ hm _ _ _ aux_sym_2124 n a => aux_sym_8303.co hm aux_sym_2124 aux_lem_21571 wz n a)
    (fun _ _ _ hm x h => AuxNs6831.aux_decl_411 aux_sym_1524 aux_sym_1033 aux_sym_9575 (by norm_num) (by norm_num) hm x h)

end aux_sym_6671.aux_sym_7961
