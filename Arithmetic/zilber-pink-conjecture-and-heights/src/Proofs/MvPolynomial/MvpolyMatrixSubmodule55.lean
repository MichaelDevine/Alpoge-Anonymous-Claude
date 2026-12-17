import Proofs.Complex.ComplexLe4
import Proofs.Matrix.MatrixSubmoduleFinset5
import Proofs.Matrix.MatrixDetSubmoduleEq48
import Proofs.MvPolynomial.MvpolyMatrixDetNeZero11
import Proofs.Finset.SubgroupFinsetCard3
import Proofs.Polynomial.PolyMatrixDet67

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.MvpolyMatrixNs15
open Matrix Complex aux_sym_6671 aux_sym_6671.L AuxNs1671.AuxStruct23 Set
open AuxNs1671.AuxNs30 (AuxStruct232 aux_sym_9214 of_complex_lem_735)
open aux_sym_4729.B.aux_sym_6119 (aux_sym_9729 aux_sym_3604 aux_sym_3506)
open AuxNs383.aux_sym_5238 (aux_sym_9434 complexDef_581)
open aux_sym_9078.F (aux_decl_279)
variable {n : ℕ} {D : aux_sym_2482 n} {μ₀ μ : aux_sym_3583 n ℂ} {Γ Γ' N : Subgroup (aux_sym_5527 n)} {γ : aux_sym_5527 n} {k k' a a' b b' δ δ' i R : ℕ} {χ χ' : aux_sym_3583 n ℚ}
  {f f' : aux_sym_2504 D μ₀ → ℂ} {B B' : aux_sym_2504 D μ₀} {V : Set (aux_sym_3583 n ℂ)}

theorem aux_lem_16759 {A : Type} {C S : Set A → Prop} {K K' : ℕ → Set A → Prop} {F F' : ℕ → ℕ} (φ ψ : ℕ → ℕ)
    (a : ∀ δ δ' V, φ δ ≤ δ' → K δ V → K' δ' V) (b : ∀ δ V, K' δ V → K (ψ δ) V) (l : ∀ x, x ≤ φ x) (h : aux_sym_3506 C S K F)
    (m : ∀ δ, φ (F (ψ δ)) ≤ F' δ) : aux_sym_3506 C S K' F' := fun V v => ⟨(h V v).1.elim fun δ k => ⟨_, a δ _ V le_rfl k⟩, fun δ k =>
  have := (h V v).2 _ (b δ V k)
  ⟨this.1, this.2.1.trans ((l _).trans (m δ)), fun W o => (this.2.2 W o).imp fun Z z => ⟨a _ _ Z (m δ) z.1, z.2⟩⟩⟩
theorem of_complex_lem_743 {A κ : Type} [Fintype κ] (X : Set A) (θ : A → κ → ℂ) : complexDef_581 X (aux_sym_9078.F.aux_sym_4243 θ) := fun 𝒞 ne cl => by
  obtain ⟨_, ⟨W, w, rfl⟩, m⟩ := set_has_maximal_iff_noetherian.2 (inferInstance : IsNoetherian (MvPolynomial κ ℂ) (MvPolynomial κ ℂ))
    ((fun W => ⨅ x ∈ W, RingHom.ker (MvPolynomial.eval (θ x))) '' 𝒞) (ne.image _)
  refine ⟨W, w, fun Y y l x u => by_contra fun z => ?_⟩
  obtain ⟨_, ⟨_, P, -, -, rfl⟩, p, q⟩ := (aux_sym_9434.1 (cl Y y)).2 x ((aux_sym_9434.1 (cl W w)).1 u) z
  refine m _ ⟨Y, y, rfl⟩ (lt_of_le_not_ge (biInf_mono l) fun e => p ?_)
  exact (e.trans (biInf_le _ u)) (by simpa only [Submodule.mem_iInf, RingHom.mem_ker] using q)
def auxDef_14271 : Prop := AuxNs1431 fun _ D μ₀ => ∀ Γ, AuxNs326 D μ₀ Γ → complexDef_581 (aux_sym_94 D μ₀) (aux_sym_4531 D μ₀ Γ)
theorem aux_lem_28627 (mu : aux_sym_2832.auxDef_8166) (aux_sym_10261 : auxDef_369) (emb : auxDef_6233) (grp : auxDef_14198) (aux_sym_1389 : auxDef_11117) (aut : auxDef_11238) (aux_sym_6886 : auxDef_8653) : auxDef_14271 := fun n D μ₀ p Γ a => by
  obtain ⟨g, r, B, 𝔲, ⟨e⟩⟩ := emb n D μ₀ p
  obtain ⟨M, M0, h⟩ := aux_sym_5807 (aux_sym_5807 (grp n D μ₀ p g r B 𝔲 e) (aux_sym_1389 g)) (mu g)
  obtain ⟨⟨⟨Γ₀, gp⟩, aux_sym_1389⟩, mu⟩ := h _ (mul_pos three_pos M0) (dvd_mul_left M 3)
  obtain ⟨𝒟⟩ := mu r 𝔲 e.aux_sym_4960.1
  obtain ⟨_, θ, _, bs⟩ := aux_sym_10261 B.D _ (mul_pos three_pos M0) (dvd_mul_right 3 M)
  obtain ⟨Λ, l, b, nm⟩ := (aut _ D μ₀ p).2.2 Γ Γ₀ a gp.1
  exact fun 𝒞 ne cl => (AuxNs334 aut aux_sym_6886 p gp.1 b (l.trans inf_le_right) nm).aux_lem_28561 (fun 𝒞 ne cl => of_complex_lem_743 _ _ 𝒞 ne fun Y y =>
    aux_sym_1389 r 𝔲 𝒟 (dvd_mul_right 3 M) B _ _ _ bs n D μ₀ e Γ₀ p gp Y (cl Y y)) 𝒞 ne fun Y y =>
      (((AuxNs334 aut aux_sym_6886 p a b (l.trans inf_le_left) nm).cl Y).1 (cl Y y)).1

def aux_sym_5258 (a b : ℕ) (χ : aux_sym_3583 n ℚ) : Prop := ∀ i, (χ i).den ∣ a ∧ |χ i| ≤ b
def aux_sym_10453 (Γ : Subgroup (aux_sym_5527 n)) (a b : ℕ) (f : aux_sym_2504 D μ₀ → ℂ) : Prop :=
  ∃ k ≤ b, ∃ χ, f ∈ Submodule.span ℂ {F | ∃ χ', AuxNs2025 D μ₀ Γ k χ' F ∧ aux_sym_9214 D χ' χ ∧ aux_sym_5258 a b χ'}
variable (D μ₀ Γ δ) in
def aux_sym_4889 : Set (aux_sym_3583 n ℂ → ℂ) := {F | ∃ f : aux_sym_2504 D μ₀ → ℂ, aux_sym_10453 Γ δ.factorial δ f ∧ ∀ μ B, AuxNs564 D μ₀ μ B → (F μ = 0 ↔ f B = 0)}
variable (D μ₀ Γ δ) in
def K : Set (aux_sym_3583 n ℂ) → Prop := aux_sym_9078.F.aux_sym_223 (aux_sym_94 D μ₀) (aux_sym_4889 D μ₀ Γ δ)
theorem aux_sym_115 (q : ℚ) : (q.num.natAbs : ℚ) = |q| * q.den := by
  rw [Nat.cast_natAbs, Int.cast_abs, ← Rat.mul_den_eq_num, abs_mul, Nat.abs_cast]
theorem aux_lem_28744 (h : AuxNs5875.aux_sym_4554 δ χ) : aux_sym_5258 δ.factorial δ χ := fun i => ⟨Nat.dvd_factorial (χ i).den_pos (h i).2,
  ((le_mul_of_one_le_right (abs_nonneg _) (Nat.one_le_cast.2 (χ i).den_pos)).trans_eq (aux_sym_115 _).symm).trans (Nat.cast_le.2 (h i).1)⟩
theorem aux_sym_5258.ht (h : aux_sym_5258 δ.factorial δ χ) (l : (δ + 1).factorial ≤ δ') : AuxNs5875.aux_sym_4554 δ' χ := fun i =>
  have d := Nat.le_of_dvd δ.factorial_pos (h i).1
  ⟨(Nat.cast_le (α := ℚ).1 ((aux_sym_115 _).trans_le ((mul_le_mul (h i).2 (Nat.cast_le.2 d) (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans_eq
    (Nat.cast_mul _ _).symm))).trans ((Nat.mul_le_mul_right _ δ.le_succ).trans l), d.trans ((Nat.factorial_le δ.le_succ).trans l)⟩
theorem aux_sym_10453.mono (h : aux_sym_10453 Γ a b f) (d : a ∣ a') (l : b ≤ b') : aux_sym_10453 Γ a' b' f :=
  let ⟨k, u, χ, s⟩ := h
  ⟨k, u.trans l, χ, Submodule.span_mono (by exact fun _ ⟨χ', x, y, z⟩ => ⟨χ', x, y, fun i => ⟨(z i).1.trans d, (z i).2.trans (Nat.cast_le.2 l)⟩⟩) s⟩
theorem aux_sym_10453.map (s : aux_sym_10453 Γ a b f) (L : (aux_sym_2504 D μ₀ → ℂ) →ₗ[ℂ] (aux_sym_2504 D μ₀ → ℂ)) (h : ∀ k χ F, AuxNs2025 D μ₀ Γ k χ F → AuxNs2025 D μ₀ Γ' k χ (L F)) :
    aux_sym_10453 Γ' a b (L f) :=
  let ⟨k, u, χ, s⟩ := s
  ⟨k, u, χ, Submodule.mem_comap.1 (Submodule.span_le.2 (by exact fun _ ⟨χ', x, y⟩ => Submodule.subset_span ⟨χ', h _ _ _ x, y⟩) s)⟩
theorem aux_sym_2407 (g : AuxNs2025 D μ₀ Γ k χ f) (g' : AuxNs2025 D μ₀ Γ k' χ' f') : AuxNs2025 D μ₀ Γ (k + k') (χ + χ') (f * f') :=
  have s := (AuxNs30.aux_lem_11445 (AuxNs30.aux_lem_31840 g)).mul (AuxNs30.aux_lem_11445 (AuxNs30.aux_lem_31840 g'))
  ⟨s.holo, fun μ B v => s.wt B ⟨μ, v⟩, fun γ c μ B v => congrArg₂ (· * ·) (g.inv γ c μ B v) (g'.inv γ c μ B v),
    fun t u μ B v => s.index t u B ⟨μ, v⟩, fun μ B v =>
      let ⟨_, c⟩ := g.bdd μ B v; let ⟨_, c'⟩ := g'.bdd μ B v; ⟨_, fun q t => norm_mul_le_of_le (c q t) (c' q t)⟩⟩
theorem aux_sym_10453.mul (h : aux_sym_10453 Γ a b f) (h' : aux_sym_10453 Γ a b' f') : aux_sym_10453 Γ a (b + b') (f * f') := by
  obtain ⟨k, u, χ, s⟩ := h
  obtain ⟨k', u', χ', s'⟩ := h'
  refine ⟨k + k', add_le_add u u', χ + χ', Submodule.span_mono ?_ ((Submodule.span_mul_span _ _ _).le (Submodule.mul_mem_mul s s'))⟩
  rintro _ ⟨F, ⟨ψ, x, y, z⟩, F', ⟨ψ', x', y', z'⟩, rfl⟩
  exact ⟨_, aux_sym_2407 x x', fun t v => by rw [add_dotProduct, add_dotProduct, y t v, y' t v], fun i =>
    ⟨(Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd (z i).1 (z' i).1), (abs_add_le _ _).trans ((add_le_add (z i).2 (z' i).2).trans_eq
      (Nat.cast_add _ _).symm)⟩⟩
theorem aux_lem_1339 : aux_sym_10453 Γ a 0 (1 : aux_sym_2504 D μ₀ → ℂ) :=
  have s := AuxNs30.aux_sym_4509.c (D := D) (μ₀ := μ₀) 1
  ⟨0, le_rfl, 0, Submodule.subset_span ⟨0, ⟨s.holo, fun μ B v => s.wt B ⟨μ, v⟩, fun _ _ _ _ _ => rfl, fun t u μ B v => s.index t u B ⟨μ, v⟩,
    fun _ _ _ => ⟨_, fun _ _ => (le_rfl : ‖(1 : ℂ)‖ ≤ _)⟩⟩, fun _ _ => rfl, fun _ => ⟨one_dvd _, by simp⟩⟩⟩
theorem aux_lem_20563 {ι : Type} (s : Finset ι) {f : ι → aux_sym_2504 D μ₀ → ℂ} (h : ∀ i, aux_sym_10453 Γ a b (f i)) : aux_sym_10453 Γ a (s.card * b) (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using aux_lem_1339
  | cons i s n e => rw [Finset.card_cons, Finset.prod_cons, add_one_mul, add_comm]; exact (h i).mul e
theorem aux_sym_10453.aux_decl_456 (h : aux_sym_10453 Γ a b f) : ∃ k ≤ b, ∃ (s : Finset (aux_sym_3583 n ℚ)) (g : aux_sym_3583 n ℚ → aux_sym_2504 D μ₀ → ℂ),
    (∀ χ ∈ s, aux_sym_5258 a b χ ∧ AuxNs2025 D μ₀ Γ k χ (g χ) ∧ ∀ χ' ∈ s, aux_sym_9214 D χ χ') ∧ ∀ B, f B = ∑ χ ∈ s, g χ B := by
  classical
  obtain ⟨k, u, χ, h⟩ := h
  obtain ⟨m, c, F, rfl⟩ := Submodule.mem_span_set'.1 h
  choose ψ x y z using fun j => (F j).2
  refine ⟨k, u, Finset.univ.image ψ, fun χ B => ∑ j with ψ j = χ, (c j • (F j).1) B, fun χ v => ⟨?_, aux_lem_17585 _ fun j w => ?_, fun χ' v' t w => ?_⟩,
    fun B => (Finset.sum_apply _ _ _).trans (Finset.sum_fiberwise_of_maps_to (fun j w => Finset.mem_image_of_mem _ w) _).symm⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 v
    exact z j
  · obtain ⟨-, rfl⟩ := Finset.mem_filter.1 w
    simpa using of_complex_lem_735 (x j) (x j) (c j) 0
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 v
    obtain ⟨j', -, rfl⟩ := Finset.mem_image.1 v'
    exact (y j t w).trans (y j' t w).symm
theorem aux_subset_lem_31 : AuxNs5875.complexFinsetSumDef_3 D μ₀ Γ δ ⊆ aux_sym_4889 D μ₀ Γ δ := fun _ ⟨k, u, s, g, x, y⟩ =>
  ⟨∑ χ ∈ s, g χ, ⟨k, u, s.eq_empty_or_nonempty.elim (fun e => ⟨0, by rw [e]; exact zero_mem _⟩) fun ⟨χ, v⟩ =>
    ⟨χ, sum_mem fun χ' w => Submodule.subset_span ⟨χ', (x χ' w).2.1, (x χ' w).2.2 χ v, aux_lem_28744 (x χ' w).1⟩⟩⟩,
      fun μ B v => (y μ B v).trans (by rw [Finset.sum_apply])⟩
theorem aux_subset_lem_220 (l : (δ + 1).factorial ≤ δ') : aux_sym_4889 D μ₀ Γ δ ⊆ AuxNs5875.complexFinsetSumDef_3 D μ₀ Γ δ' := fun _ ⟨_, h, y⟩ =>
  let ⟨k, u, s, g, x, e⟩ := h.aux_decl_456
  ⟨k, u.trans (δ.le_succ.trans ((Nat.self_le_factorial _).trans l)), s, g, fun χ v => ⟨(x χ v).1.ht l, (x χ v).2⟩,
    fun μ B v => (y μ B v).trans (by rw [e])⟩
theorem aux_subset_lem_30 (l : δ ≤ δ') : aux_sym_4889 D μ₀ Γ δ ⊆ aux_sym_4889 D μ₀ Γ δ' := fun _ ⟨f, h, y⟩ => ⟨f, h.mono (Nat.factorial_dvd_factorial l) l, y⟩
theorem aux_subset_lem_153 : aux_sym_4889 D μ₀ Γ δ ⊆ aux_sym_4531 D μ₀ Γ := fun _ h =>
  let ⟨k, _, s, g, x, y⟩ := aux_subset_lem_220 le_rfl h; ⟨k, s, g, fun χ v => (x χ v).2, y⟩
theorem aux_mem_lem_1229 {F} (h : F ∈ aux_sym_4531 D μ₀ Γ) : ∃ δ, F ∈ aux_sym_4889 D μ₀ Γ δ := by
  obtain ⟨k, s, g, x, y⟩ := h
  obtain ⟨m, z⟩ := (((s ×ˢ Finset.univ).image fun p : _ × Fin n => max (p.1 p.2).num.natAbs (p.1 p.2).den).finite_toSet).bddAbove
  exact ⟨max k m, aux_subset_lem_31 ⟨k, le_max_left _ _, s, g, fun χ v => ⟨fun i => max_le_iff.1 ((z (Finset.mem_image_of_mem _
    (Finset.mk_mem_product v (Finset.mem_univ i)))).trans (le_max_right _ _)), x χ v⟩, y⟩⟩
theorem aux_sym_1771 (h : complexDef_581 (aux_sym_94 D μ₀) (aux_sym_4531 D μ₀ Γ)) : aux_sym_9729 (aux_sym_9078.F.aux_sym_223 (aux_sym_94 D μ₀) (aux_sym_4531 D μ₀ Γ)) (K D μ₀ Γ) := by
  refine ⟨fun ⟨T, t, e⟩ => ⟨T, t.trans aux_subset_lem_153, e⟩, ?_, fun l ⟨T, t, e⟩ => ⟨T, t.trans (aux_subset_lem_30 l), e⟩⟩
  rintro _ ⟨T, t, rfl⟩
  obtain ⟨_, ⟨δ, rfl⟩, m⟩ := h (range fun δ : ℕ => {μ ∈ aux_sym_94 D μ₀ | ∀ F ∈ T ∩ aux_sym_4889 D μ₀ Γ δ, F μ = 0}) (range_nonempty _) (by
    rintro _ ⟨δ, rfl⟩
    exact ⟨_, inter_subset_left.trans t, rfl⟩)
  refine ⟨δ, _, inter_subset_right, Subset.antisymm (fun J a => ⟨a.1, fun f b => a.2 f b.1⟩) fun J a => ⟨a.1, fun f b => ?_⟩⟩
  obtain ⟨k, z⟩ := aux_mem_lem_1229 (t b)
  exact (m ⟨max δ k, rfl⟩ (fun J a => ⟨a.1, fun f b => a.2 f ⟨b.1, aux_subset_lem_30 (le_max_left _ _) b.2⟩⟩) a).2 f ⟨b, aux_subset_lem_30 (le_max_right _ _) z⟩

def aux_sym_192 (γ : aux_sym_5527 n) : aux_sym_2504 D μ₀ → aux_sym_2504 D μ₀ := AuxNs30.aux_sym_192 (aux_sym_7426 ℂ γ⁻¹)
theorem aux_lem_29333 (γ β : aux_sym_5527 n) (B : aux_sym_2504 D μ₀) : aux_sym_192 (γ * β) B = aux_sym_192 γ (aux_sym_192 β B) := by
  rw [aux_sym_192, _root_.mul_inv_rev, aux_eq_lem_4990]; exact (AuxNs30.aux_lem_29333 _ _).symm
theorem aux_eq_lem_10464 (h : AuxNs2025 D μ₀ Γ k χ f) (u : γ ∈ Γ) (v : AuxNs564 D μ₀ μ B) : f (aux_sym_192 γ B) = f B := h.inv _ (inv_mem u) μ B v
variable (c : AuxStruct232 D μ₀)
def H : Subgroup (aux_sym_5527 n) where
  carrier := {γ | aux_sym_5908 D μ₀ γ}
  mul_mem' := fun {γ β} u v => show auxDef_4889 D μ₀ _ by rw [aux_eq_lem_4990]; exact (c.grp _ _ u v).1
  one_mem' := show auxDef_4889 D μ₀ _ by rw [aux_eq_lem_9070]; exact ⟨by simp, by simp, by simp, by simp⟩
  inv_mem' := fun {γ} u => show auxDef_4889 D μ₀ _ by rw [← inv_eq_right_inv (aux_eq_lem_10532 γ).1]; exact (c.grp _ _ u u).2
variable {c}
theorem aux_sym_53 (h : γ ∈ H c) (v : AuxNs564 D μ₀ μ B) : AuxNs564 D μ₀ (ac γ μ) (aux_sym_192 γ B) := aux_sym_5908.aux_sym_53 (inv_mem h :) v
theorem aux_lem_27895 (h : γ ∈ H c) (m : ∀ β ∈ Γ', γ * β * γ⁻¹ ∈ Γ) (a : AuxNs2025 D μ₀ Γ k χ f) : AuxNs2025 D μ₀ Γ' k χ (f ∘ aux_sym_192 γ) :=
  ⟨a.holo.comp (fun B _ => (AuxNs30.analytic_of_complex_lem_5 _ B).analyticWithinAt) fun _ ⟨_, v⟩ => ⟨_, aux_sym_53 h v⟩,
    fun _ _ v g d => (congrArg (f · * _) (AuxNs30.eq_of_complex_lem_928 _)).trans (a.wt _ _ (aux_sym_53 h v) g d),
    fun β u _ B v => (congrArg f (show aux_sym_192 γ (aux_sym_192 β⁻¹ B) = aux_sym_192 (γ * β⁻¹ * γ⁻¹) (aux_sym_192 γ B) by
      rw [← aux_lem_29333, ← aux_lem_29333, inv_mul_cancel_right])).trans (aux_eq_lem_10464 a (m _ (inv_mem u)) (aux_sym_53 h v)),
    fun s u _ B v => (congrArg f ((AuxNs30.aux_lem_29333 _ _).trans ((congrArg (AuxNs30.aux_sym_192 · B) (aux_sym_5908.aux_sym_344 (inv_mem h :) u).symm).trans
      (AuxNs30.aux_lem_29333 _ _).symm))).trans (a.index s u _ _ (aux_sym_53 h v)),
    fun μ B v => (a.bdd μ B v).imp fun _ e b t => (congrArg (‖f ·‖) ((AuxNs30.aux_lem_29333 _ _).trans (congrArg (AuxNs30.aux_sym_192 · B) (by
      rw [← complex_eq_lem_336]; exact (Matrix.map_mul (f := ofRealHom)).symm)))).trans_le (e _ (c.grp _ _ t (inv_mem h :)).1)⟩
variable (c)
include c
theorem complex_iff_lem_66 : K D μ₀ Γ δ V ↔ V ⊆ aux_sym_94 D μ₀ ∧ ∀ y B, AuxNs564 D μ₀ y B → y ∉ V → ∃ f : aux_sym_2504 D μ₀ → ℂ, aux_sym_10453 Γ δ.factorial δ f ∧ f B ≠ 0 ∧
    ∀ x ∈ V, ∀ B', AuxNs564 D μ₀ x B' → f B' = 0 := by
  classical
  refine aux_sym_9434.trans (and_congr_right fun _ => ⟨fun h y B v z => ?_, fun h y u z => ?_⟩)
  · obtain ⟨F, ⟨f, s, e⟩, p, q⟩ := h y v.1 z
    exact ⟨f, s, mt (e y B v).2 p, fun x u B' w => (e x B' w).1 (q x u)⟩
  obtain ⟨B, v⟩ := c.ex y u
  obtain ⟨f, s, p, q⟩ := h y B v z
  obtain ⟨k, -, t, g, x, e⟩ := s.aux_decl_456
  refine ⟨fun μ => if ∀ B, AuxNs564 D μ₀ μ B → f B = 0 then 0 else 1, ⟨f, s, fun μ B u => ⟨fun e => by_contra fun z =>
    one_ne_zero ((if_neg fun y => z (y B u)).symm.trans e), fun z => if_pos fun B' u' => ?_⟩⟩,
    (if_neg fun y => p (y B v)).trans_ne one_ne_zero, fun x u => if_pos (q x u)⟩
  obtain ⟨w, d, rfl⟩ := c.two μ B' B u' u
  rw [e, ← Finset.sum_congr rfl fun χ v => (x χ v).2.1.wt μ B' u' w d, ← Finset.sum_mul]
  exact mul_eq_zero_of_left ((e _).symm.trans z) _
theorem aux_decl_130 (a : AuxNs326 D μ₀ Γ) (h : aux_sym_9078.F.aux_sym_223 (aux_sym_94 D μ₀) (aux_sym_4531 D μ₀ Γ) V) : aux_decl_279 ac Γ V ⊆ V :=
  fun _ ⟨_, u, x, v, e⟩ => (c.aux_decl_443 a h).le ⟨x, v, e ▸ aux_decl_23 u x⟩
omit c in
theorem aux_sym_4329 (h : AuxNs5875.AuxNs73 D μ₀ Γ i) : AuxNs326 D μ₀ Γ := ⟨h.1, h.2.elim fun T k => ⟨T, T.finite_toSet, k.2⟩⟩
variable (nm : ∀ γ ∈ H c, ∀ β ∈ N, γ * β * γ⁻¹ ∈ N)
include nm
theorem aux_lem_25719 (h : γ ∈ H c) (v : K D μ₀ N δ V) : K D μ₀ N δ (ac γ '' V) := by
  rw [complex_iff_lem_66 c] at v ⊢
  refine ⟨forall_mem_image.2 fun x u => aux_sym_5908.aux_sym_208 h (v.1 u), fun y B w z => ?_⟩
  obtain ⟨f, s, p, q⟩ := v.2 _ _ (aux_sym_53 (inv_mem h) w) fun u => z ⟨_, u, aux_eq_lem_16411 γ⁻¹ y⟩
  exact ⟨_, s.map (LinearMap.funLeft ℂ ℂ (aux_sym_192 γ⁻¹)) fun _ _ _ => aux_lem_27895 (inv_mem h) (nm _ (inv_mem h)), p,
    forall_mem_image.2 fun x u B' w => q x u _ (aux_eq_lem_16411 γ x ▸ aux_sym_53 (inv_mem h) w)⟩
theorem aux_lem_31363 (h : AuxNs5875.AuxNs73 D μ₀ N i) (l : Γ ≤ H c) (v : K D μ₀ N δ V) : K D μ₀ Γ (i ^ 2 * δ) (aux_decl_279 ac Γ V) := by
  have aux_sym_1850 := aux_decl_130 c (aux_sym_4329 h) (v.imp fun T t => ⟨t.1.trans aux_subset_lem_153, t.2⟩)
  obtain ⟨-, S, s1, s2⟩ := h
  obtain ⟨Q, _, o, aux_sym_9003, aux_sym_6212, aux_sym_2337⟩ := aux_sym_4729.B.aux_sym_7106.aux_lem_184 (Λ := Γ) fun γ u => s2 γ (l u)
  replace aux_sym_9003 := aux_sym_9003.trans s1
  refine (complex_iff_lem_66 c).2 ⟨fun _ ⟨γ, u, x, w, e⟩ => e ▸ aux_sym_5908.aux_sym_208 (l u) (((complex_iff_lem_66 c).1 v).1 w), fun y B w z => ?_⟩
  choose f f1 f2 aux_sym_2616 using fun q => ((complex_iff_lem_66 c).1 (aux_lem_25719 c nm (l (inv_mem (aux_sym_6212 q))) v)).2 y B w fun ⟨x, u, e⟩ =>
    z ⟨_, inv_mem (aux_sym_6212 q), x, u, e.symm⟩
  have h1 := aux_lem_20563 Finset.univ f1
  have h2 : (∏ q, f q) B ≠ 0 := (Finset.prod_apply _ _ _).trans_ne (Finset.prod_ne_zero_iff.2 fun q _ => f2 q)
  have h3 : ∀ γ ∈ Γ, ∀ x ∈ V, ∀ B', AuxNs564 D μ₀ (ac γ x) B' → (∏ q, f q) B' = 0 := fun γ u x t B' w =>
    (aux_sym_2337 γ u).1.elim fun q d => (Finset.prod_apply _ _ _).trans (Finset.prod_eq_zero (Finset.mem_univ q)
      (aux_sym_2616 q _ ⟨_, aux_sym_1850 ⟨_, d, x, t, rfl⟩, by rw [aux_eq_lem_7710, aux_eq_lem_16411]⟩ B' w))
  generalize ∏ q, f q = g at h1 h2 h3
  obtain ⟨q₀, d⟩ := (aux_sym_2337 1 (one_mem _)).1
  rw [mul_one] at d
  obtain ⟨j, aux_sym_7167, aux_sym_4350⟩ : ∃ j < Fintype.card Q, ∑ q, g (aux_sym_192 (o q) B) ^ (j + 1) ≠ 0 := by_contra fun e => h2 (by
    obtain ⟨_, -, t, g', x, y⟩ := h1.aux_decl_456
    rw [y, ← Finset.sum_congr rfl fun χ u => aux_eq_lem_10464 (x χ u).2.1 d w, ← y]
    exact aux_sym_4729.B.aux_sym_7106.aux_decl_383 (fun q => g (aux_sym_192 (o q) B)) (fun j u => by_contra fun t => e ⟨j, u, t⟩) q₀)
  have e : ∀ F : aux_sym_2504 D μ₀ → ℂ, (∑ q, LinearMap.funLeft ℂ ℂ (aux_sym_192 (o q))) F = fun B => ∑ q, F (aux_sym_192 (o q) B) := fun F =>
    (LinearMap.sum_apply _ _ _).trans (funext fun B => Finset.sum_apply _ _ _)
  have a := (aux_lem_20563 (Finset.range (j + 1)) fun _ => h1).map (Γ' := Γ) (∑ q, LinearMap.funLeft ℂ ℂ (aux_sym_192 (o q))) fun k χ F a => by
    have b := aux_lem_17585 Finset.univ fun q _ => aux_lem_27895 (l (aux_sym_6212 q)) (nm _ (l (aux_sym_6212 q))) a
    rw [e]
    refine ⟨b.holo, b.wt, fun β u x B' t => ?_, b.index, b.bdd⟩
    obtain ⟨π, p⟩ := (aux_sym_2337 _ (inv_mem u)).2
    exact (π.sum_comp fun q => F (aux_sym_192 (o q) (aux_sym_192 β⁻¹ B'))).symm.trans (Finset.sum_congr rfl fun q _ => (congrArg F (by
      rw [← aux_lem_29333, ← aux_lem_29333, inv_mul_cancel_right])).trans (aux_eq_lem_10464 a (p q) (aux_sym_53 (l (aux_sym_6212 q)) t)))
  rw [e, Finset.prod_const, Finset.card_range] at a
  have i0 := aux_sym_7167.trans_le aux_sym_9003
  refine ⟨_, a.mono (Nat.factorial_dvd_factorial (Nat.le_mul_of_pos_left _ (pow_pos (Nat.zero_lt_of_lt i0) 2)))
    ((Nat.mul_le_mul i0 (Nat.mul_le_mul_right δ aux_sym_9003)).trans_eq (by ring)), aux_sym_4350, ?_⟩
  rintro _ ⟨γ, u, x, t, rfl⟩ B' w
  exact Finset.sum_eq_zero fun q _ => (congrArg (· ^ (j + 1)) (h3 _ (mul_mem (aux_sym_6212 q) u) x t _ (aux_eq_lem_7710 _ γ x ▸ aux_sym_53 (l (aux_sym_6212 q)) w))).trans
    (zero_pow j.succ_ne_zero)
omit c nm in
@[reducible] def aux_sym_9440 (n : ℕ) : MulAction (aux_sym_5527 n) (aux_sym_3583 n ℂ) where
  smul := ac
  one_smul := aux_eq_lem_2585
  mul_smul := aux_eq_lem_7710
attribute [local instance] aux_sym_9440
theorem aux_sym_626 (aut : auxDef_11238) (sp : auxDef_14252) (aux_sym_7769 : auxDef_14271) (p : μ₀ ∈ aux_sym_8060 D) (h : AuxNs5875.AuxNs73 D μ₀ N i) (h' : AuxNs5875.AuxNs73 D μ₀ Γ R) (l : N ≤ Γ) :
    ∃ T : Finset (aux_sym_5527 n), T.card ≤ i ∧ aux_sym_3604 Γ T (i ^ 2) (aux_sym_9078.F.aux_sym_223 (aux_sym_94 D μ₀) (aux_sym_4531 D μ₀ N)) (aux_sym_9078.F.aux_sym_223 (aux_sym_94 D μ₀) (aux_sym_4531 D μ₀ Γ))
      (AuxNs5216 D μ₀ N) (AuxNs5216 D μ₀ Γ) (K D μ₀ N) (K D μ₀ Γ) := by
  classical
  obtain ⟨T, t1, t2⟩ := h.2
  have d := aux_sym_7769 _ D μ₀ p N (aux_sym_4329 h)
  refine ⟨T.filter (· ∈ Γ), (Finset.card_filter_le _ _).trans t1, aux_sym_1771 d, aux_sym_1771 (aux_sym_7769 _ D μ₀ p Γ (aux_sym_4329 h')),
    (aux_sym_1771 d).aux_sym_5653 ((complex_iff_lem_66 c (δ := 0)).2 ⟨empty_subset _, fun _ _ _ _ => ⟨1, aux_lem_1339, one_ne_zero, nofun⟩⟩), fun Y Z y z =>
      aux_sym_9434.2 ⟨union_subset (aux_sym_9434.1 y).1 (aux_sym_9434.1 z).1, fun x u n =>
        let ⟨_, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := (aux_sym_9434.1 y).2 x u fun v => n (.inl v)
        let ⟨_, c1, c2, aux_sym_10146⟩ := (aux_sym_9434.1 z).2 x u fun v => n (.inr v)
        ⟨_, aux_mem_lem_708 aux_sym_8407 c1, mul_ne_zero aux_sym_6691 c2, fun σ v => mul_eq_zero.2 (v.imp (aux_sym_5404 σ) (aux_sym_10146 σ))⟩⟩, d, fun t m => (Finset.mem_filter.1 m).2,
    fun γ g => ?_, fun ⟨S, z, e⟩ => ⟨S, fun F m => (z m).imp fun f y => ⟨y.1.map .id fun _ _ _ a =>
      ⟨a.holo, a.wt, fun γ g => a.inv γ (l g), a.index, a.bdd⟩, y.2⟩, e⟩,
    fun {δ 𝒱} ⟨V, v⟩ k => aux_sym_9434.2 ⟨(sInter_subset_of_mem v).trans (aux_sym_9434.1 (k V v)).1, fun x u z => ?_⟩,
    fun k => ⟨fun γ g => aux_lem_25719 c nm (h'.1 γ g) k, aux_lem_31363 c nm h h'.1 k⟩, aux_decl_130 c (aux_sym_4329 h'), fun Y => ?_, fun z => ⟨(sp _ D μ₀ p N _ (aux_sym_4329 h) z).1, ?_⟩⟩
  · obtain ⟨t, m, u⟩ := t2 γ (h'.1 γ g)
    exact ⟨t, Finset.mem_filter.2 ⟨m, by simpa using mul_mem g (inv_mem (l u))⟩, fun Y y => aux_sym_4729.B.aux_sym_6119.aux_eq_lem_17 (aux_decl_130 c (aux_sym_4329 h) y) u⟩
  · obtain ⟨W, w, y⟩ : ∃ W ∈ 𝒱, x ∉ W := by simpa using z
    exact ((aux_sym_9434.1 (k W w)).2 x u y).imp fun F a => ⟨a.1, a.2.1, fun σ s => a.2.2 σ (s W w)⟩
  · simp only [aux_iff_lem_637 aut p]
    exact ⟨fun ⟨U, u, t, e⟩ => ⟨_, ⟨U, u, t, rfl⟩, e.trans (aux_eq_lem_3367 l).symm⟩, fun ⟨_, ⟨U, u, t, e⟩, e'⟩ => ⟨U, u, t,
      e'.trans ((congrArg _ e).trans (aux_eq_lem_3367 l))⟩⟩
  · intro γ g
    replace g : γ ∈ H c := h'.1 γ g
    obtain ⟨U, u, t, rfl⟩ := (aux_iff_lem_637 aut p).1 z
    obtain ⟨U', u', e⟩ := aux_eq_lem_7843 g u
    refine (aux_iff_lem_637 aut p).2 ⟨U', u', e ▸ t.image _, e ▸ Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨_, ⟨β, v, x, m, rfl⟩, rfl⟩
      exact ⟨_, nm _ g β v, _, ⟨x, m, rfl⟩, show ac γ _ = _ by rw [aux_eq_lem_7710, aux_eq_lem_16411, aux_eq_lem_7710]⟩
    · rintro _ ⟨β, v, _, ⟨x, m, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, nm _ (inv_mem g) β v, x, m, rfl⟩, show ac γ _ = _ by simp only [← aux_eq_lem_7710]; simp [mul_assoc]⟩
end AuxNs1671.MvpolyMatrixNs15
namespace AuxNs5875
open aux_sym_6671 AuxNs1671 AuxNs1671.MvpolyMatrixNs15 aux_sym_3620

theorem aux_lem_1664 (aut : auxDef_11238) (sp : auxDef_14252) (aux_sym_7769 : auxDef_14271) : auxDef_13616 := fun n D μ₀ p Λ Γ R C aux_sym_7269 _ a b aux_sym_1403 h => by
  have c : AuxNs30.AuxStruct232 D μ₀ := ⟨(aut _ D μ₀ p).1, fun μ u => ((aut _ D μ₀ p).2.1 μ u).1, fun _ => AuxNs5249.aux_lem_5061 aut p, fun _ _ _ => AuxNs5249.det_complex_ne_zero_lem_3 aut p⟩
  obtain ⟨T, t1, t2⟩ := b.2
  obtain ⟨T', h_step_20771, h_step_41731⟩ := a.2
  obtain ⟨N, U, n1, aux_sym_6544, aux_sym_1186, aux_sym_9071, aux_sym_9878⟩ := aux_sym_4729.B.aux_sym_6119.aux_sym_216 (H := H c) t2 h_step_41731
  have i : AuxNs73 D μ₀ N (R * R).factorial := ⟨fun γ g => b.1 γ (n1 g), U, aux_sym_9071.trans (Nat.factorial_le (Nat.mul_le_mul t1 h_step_20771)), aux_sym_9878⟩
  obtain ⟨P, -, u⟩ := aux_sym_626 c aux_sym_1186 aut sp aux_sym_7769 p i b n1
  obtain ⟨Q, aux_sym_1323, q⟩ := aux_sym_626 c aux_sym_1186 aut sp aux_sym_7769 p i a aux_sym_6544
  let := aux_sym_9440 n
  refine aux_lem_16759 (fun x => (x + 1).factorial) id (fun _ _ _ l ⟨T, t, e⟩ => ⟨T, t.trans (aux_subset_lem_220 l), e⟩) (fun _ _ ⟨T, t, e⟩ => ⟨T, t.trans aux_subset_lem_31, e⟩)
    (fun x => x.le_succ.trans (Nat.self_le_factorial _)) (u.up (pow_pos (Nat.factorial_pos _) 2) (q.aux_decl_44 (aux_lem_16759 (K := AuxNs200 D μ₀ Λ) id
      (fun x => (x + 1).factorial) (fun _ _ _ l ⟨T, t, e⟩ => ⟨T, t.trans (aux_subset_lem_31.trans (aux_subset_lem_30 l)), e⟩)
      (fun _ _ ⟨T, t, e⟩ => ⟨T, t.trans (aux_subset_lem_220 le_rfl), e⟩) (fun _ => le_rfl) h fun _ => le_rfl))) fun δ => ?_
  have f : ∀ {j x}, Le (j + 3) (x + R) (R * R).factorial := ((Le.aux_decl_256 (Nat.le_add_left _ _)).mul (Le.aux_decl_256 (Nat.le_add_left _ _))).aux_lem_357
  have s : ∀ {x a}, Le 99 (x + R) a → a ≤ aux_sym_4729.A 1 (x + R) := fun l =>
    have : 65536 ≤ R := aux_sym_7269
    (aux_sym_10407 (aux_sym_6058.mono aux_sym_7269 (Nat.le_add_left _ _)) l).trans (aux_le_lem_10503 (by omega) (by omega))
  exact s (((f.pow Le.aux_sym_373).mul ((Le.pow Le.aux_sym_373 (Le.aux_sym_224 aux_sym_1323 f)).mul ((Le.aux_sym_224 aux_sym_1323 f).mul (Le.aux_decl_256 ((aux_sym_1403
    (s (((f.pow Le.aux_sym_373).mul (Le.aux_decl_256 (Nat.le_add_right _ _))).add Le.aux_sym_373).aux_lem_357)).trans (Nat.le_add_right _ _)))))).add Le.aux_sym_373).aux_lem_357
theorem aux_sym_204 (a : AuxStruct182) (x : AuxStruct44) (emb : auxDef_6233) (grp : auxDef_14198) (aux_sym_1389 : auxDef_11117) (aut : auxDef_11238) (aux_sym_6886 : auxDef_8653) (sp : auxDef_14252) : auxDef_13616 :=
  aux_lem_1664 aut sp (aux_lem_28627 a.b.fld_2600 x.base emb grp aux_sym_1389 aut aux_sym_6886)
end AuxNs5875
