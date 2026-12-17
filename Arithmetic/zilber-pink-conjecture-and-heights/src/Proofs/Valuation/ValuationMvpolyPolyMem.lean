import Proofs.Derivation.DerivationMvpolyMatrixDefs2
import Proofs.IntermediateField.IntermediateFieldValuationDerivation69
import Proofs.MvPolynomial.MvpolyMatrixDetEq65

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_67.B
open aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.aux_sym_4702.aux_sym_6157.aux_sym_6412 MvPolynomial aux_sym_6671.AuxNs6506 aux_sym_6671.AuxNs462.T
variable {T : aux_sym_6157} {m : T.aux_sym_6412} {V : ValuationSubring ℂ} {A : Subgroup T.G} {x x' : T.X} {ι : Type} {H F : T.X → ℂ} {j : ℕ}

theorem spec [Fintype ι] (c : ι → ℂ) (g : ι → T.R) (h : ∀ x, ∑ i, c i * T.ev x (g i) = 0) (Λ : ℂ →ₗ[aux_sym_4014] aux_sym_4014) :
    ∑ i, Λ (c i) • g i = 0 := by
  let b := Module.Basis.ofVectorSpace aux_sym_4014 T.R
  have li : LinearIndependent ℂ fun k x => T.ev x (b k) := LinearIndependent.comp (T.ind _ b.linearIndependent.linearIndepOn_id)
    (fun k => ⟨b k, k, rfl⟩) fun _ _ e => b.injective (congrArg Subtype.val e)
  let φ := (Finsupp.mapRange.linearMap (Algebra.linearMap aux_sym_4014 ℂ)).comp b.repr.toLinearMap
  have e : ((Finsupp.linearCombination ℂ fun k x => T.ev x (b k)).restrictScalars aux_sym_4014).comp φ =
      LinearMap.pi fun x => (T.ev x).toLinearMap := b.ext fun k => by ext x; simp [φ]
  have z : ∑ i, c i • φ (g i) = 0 := linearIndependent_iff.1 li _ (by
    rw [map_sum]; ext x
    refine Eq.trans ?_ (h x)
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; exact congrArg (c i * · x) (LinearMap.congr_fun e (g i)))
  refine b.repr.injective (Finsupp.ext fun k => ?_)
  have := congrArg (fun F => Λ (F k)) z
  simp only [Finsupp.finset_sum_apply, map_sum, map_smul, Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply, map_zero] at this ⊢
  refine (Finset.sum_congr rfl fun i _ => ?_).trans this
  rw [mul_comm, mul_comm (c i)]
  exact (Λ.map_smul _ _).symm
theorem sum_mem_of_linear_map_complex_lem [Fintype ι] {c : ι → ℂ} {g : ι → T.R} (e : ∀ x, H x = ∑ i, c i * T.ev x (g i)) (h : ∀ a ∈ A, ∀ x, H (a • x) = H x)
    (Λ : ℂ →ₗ[aux_sym_4014] aux_sym_4014) : ∑ i, Λ (c i) • g i ∈ T.aux_sym_35 A := fun a k => by
  have := spec c (fun i => T.ρ a (g i) - g i) (fun x => by
    simp only [map_sub, mul_sub, Finset.sum_sub_distrib, aux_eq_lem_303, ← e, h _ (inv_mem k), sub_self]) Λ
  simpa only [smul_sub, Finset.sum_sub_distrib, sub_eq_zero, map_sum, map_smul] using this
theorem aux_sym_1381 {S : Set T.R} (h : H ∈ Submodule.span ℂ ((fun f x => T.ev x f) '' S)) :
    ∃ (l : ℕ) (c : Fin l → ℂ) (f : Fin l → T.R), (∀ i, f i ∈ S) ∧ ∀ x, H x = ∑ i, c i * T.ev x (f i) := by
  obtain ⟨l, c, g, rfl⟩ := Submodule.mem_span_set'.1 h
  choose f a b using fun i => (g i).2
  exact ⟨l, c, f, a, fun x => by simp only [Finset.sum_apply, ← b, Pi.smul_apply, smul_eq_mul]⟩
def AuxNs5964 (T : aux_sym_6157) : Subalgebra ℂ (T.X → ℂ) := Algebra.adjoin ℂ (Set.range fun f x => T.ev x f)
theorem complex_sum_eq_lem_24 (h : H ∈ AuxNs5964 T) (i : ∀ a ∈ A, ∀ x, H (a • x) = H x) :
    ∃ (l : ℕ) (c : Fin l → ℂ) (f : Fin l → T.R), (∀ i, f i ∈ T.aux_sym_35 A) ∧ ∀ x, H x = ∑ i, c i * T.ev x (f i) := by
  obtain ⟨l, c, g, -, e⟩ := aux_sym_1381 (S := Set.univ) (Submodule.span_mono (fun _ q => Set.image_univ.ge ((Submonoid.closure_le (S :=
    MonoidHom.mrange (Pi.ringHom fun x => (T.ev x : T.R →+* ℂ)))).2 (fun _ => id) q)) ((Algebra.adjoin_eq_span ℂ _).le h))
  refine aux_sym_1381 (Submodule.span_mono ?_ (Set.mem_of_eq_of_mem (by ext x; simp [e]) (aux_sym_3244 (k := aux_sym_4014) Finset.univ c fun i x => T.ev x (g i))))
  rintro _ ⟨Λ, rfl⟩
  exact ⟨_, sum_mem_of_linear_map_complex_lem e i Λ, by ext x; simp [Algebra.smul_def]⟩
theorem aeval_eq_of_mvpoly_complex_lem_4 {R : Type} [CommRing R] [Algebra R ℂ] (y : ι → T.X → ℂ) (P : MvPolynomial ι R) (x : T.X) :
    aeval y P x = aeval (y · x) P := comp_aeval_apply _ (Pi.evalAlgHom R (fun _ => ℂ) x) P
def aux_sym_10140 (y : ι → T.R) (u : T.R) (F : T.X → ℂ) : Prop := ∀ x₀, T.ev x₀ u ≠ 0 → ∃ P Q : MvPolynomial ι ℂ,
  aeval (fun i => T.ev x₀ (y i)) Q ≠ 0 ∧ ∀ x, T.ev x u ≠ 0 → F x * aeval (fun i => T.ev x (y i)) Q = aeval (fun i => T.ev x (y i)) P
theorem aux_sym_229 [Finite ι] {y : ι → T.R} {u : T.R} (h : aux_sym_10140 y u F) {c} (k : c ∈ m.χ) :
    ∃ n, (fun x => T.ev x ((m.aux_sym_176 c * u) ^ (n + 1)) * F x) ∈ AuxNs5964 T := by
  let Y : Option (ι ⊕ m.κ) → T.R := fun o => o.elim u (Sum.elim y m.z)
  let ε : MvPolynomial _ ℂ →ₐ[ℂ] (T.X → ℂ) := aeval fun i x => T.ev x (Y i)
  have r : ∀ P, ε P ∈ AuxNs5964 T := fun P => (Algebra.adjoin_mono (Set.range_comp_subset_range Y _))
    ((Algebra.adjoin_range_eq_range_aeval ℂ _).ge ⟨P, rfl⟩)
  let 𝔞 : Ideal (MvPolynomial (Option (ι ⊕ m.κ)) ℂ) := ⟨⟨⟨{Q | ε Q * F ∈ AuxNs5964 T}, fun a b => by
    simpa only [Set.mem_setOf_eq, map_add, add_mul] using add_mem a b⟩, by simp⟩, fun P Q a => by
      simpa only [Set.mem_setOf_eq, smul_eq_mul, map_mul, mul_assoc] using mul_mem (r P) a⟩
  obtain ⟨n, e⟩ : (c.prod fun i j => X (some (.inr i)) ^ j) * X none ∈ 𝔞.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    refine fun ξ z => by_contra fun n => ?_
    simp only [map_mul, Finsupp.prod, map_prod, map_pow, aeval_X, mul_eq_zero, not_or, Finset.prod_eq_zero_iff, not_exists, not_and] at n
    obtain ⟨A, l, fx⟩ := m.aux_lem_22754 Y
    obtain ⟨x, e⟩ := m.aux_sym_9066 (aeval Y) (aeval ξ) l.op (fun s => (Algebra.adjoin_le (S := aux_sym_4831 A) (Set.range_subset_iff.2 fx))
      ((Algebra.adjoin_range_eq_range_aeval aux_sym_4014 _).ge ⟨s, rfl⟩)) (fun s q => (aeval_map_algebraMap ℂ ξ s).symm.trans (z _ (show _ ∈ AuxNs5964 T by
        rw [show ε (map (algebraMap aux_sym_4014 ℂ) s) = 0 from _root_.funext fun x => by
          rw [aeval_eq_of_mvpoly_complex_lem_4, aeval_map_algebraMap, ← comp_aeval_apply, q, map_zero]; rfl, zero_mul]; exact zero_mem _)))
      (fun i => X (some (.inr i))) (fun i => aeval_X _ _) ⟨c, k, fun i a q => n.1 i a (by
        rw [aeval_X] at q; rw [q, zero_pow (Finsupp.mem_support_iff.1 a)])⟩
    obtain rfl : ξ = fun i => T.ev x (Y i) := _root_.funext fun i => by simpa using e (X i)
    obtain ⟨P, Q, a, b⟩ := h x n.2
    refine mul_ne_zero n.2 a (Eq.trans ?_ (z (X none * rename (some ∘ .inl) Q) (show _ ∈ AuxNs5964 T from
      Set.mem_of_eq_of_mem (Eq.symm ?_) (r (X none * rename (some ∘ .inl) P)))))
    · rw [map_mul, aeval_X, aeval_rename]; rfl
    · ext x
      simp only [ε, Pi.mul_apply, aeval_eq_of_mvpoly_complex_lem_4, map_mul, aeval_X, aeval_rename]
      by_cases q : T.ev x u = 0
      · simp [Y, q]
      · exact (congrArg _ ((b x q).symm.trans (mul_comm _ _))).trans (mul_assoc _ _ _).symm
  refine ⟨n, Set.mem_of_eq_of_mem ?_ (show _ ∈ AuxNs5964 T from 𝔞.pow_mem_of_pow_mem e n.le_succ)⟩
  ext x
  simp [ε, Y, aux_sym_6412.aux_sym_176, Finsupp.prod]
theorem aux_sym_81 [Fintype ι] (a ξ : ι → V) (u : V.valuation (∑ i, (a i).1 * ξ i) = 1) : ∃ l : ι → aux_sym_4014, (∀ i, (l i : ℂ) ∈ V) ∧
    V.valuation (∑ i, (l i).1 * ξ i) = 1 ∧ ∀ η : ι → V, (∀ i, (η i).1 ∈ aux_sym_4014) → V.valuation (∑ i, (l i).1 * η i) = 1 →
      V.valuation (∑ i, (a i).1 * η i) = 1 := by
  let r := IsLocalRing.residue V
  have aux_sym_5336 : ∀ a : V, V.valuation a = 1 ↔ r a ≠ 0 := fun a => ((IsLocalRing.residue_ne_zero_iff_isUnit a).trans (V.valuation_eq_one_iff a)).symm
  have aux_sym_5555 : ∀ a ξ : ι → V, V.valuation (∑ i, (a i).1 * ξ i) = 1 ↔ ∑ i, r (a i) • r (ξ i) ≠ 0 := fun a ξ => by
    simpa using aux_sym_5336 (∑ i, a i * ξ i)
  let k : Subfield (IsLocalRing.ResidueField V) := ⟨(aux_sym_4014.toSubalgebra.toSubring.comap V.subtype).map r, by
    rintro _ ⟨c, q, rfl⟩
    by_cases z : r c = 0
    · exact ⟨c, q, by rw [z, inv_zero]⟩
    have v := (aux_sym_5336 c).2 z
    exact ⟨⟨c.1⁻¹, inv_mem' V v.not_lt⟩, aux_sym_4014.inv_mem q, eq_inv_of_mul_eq_one_left ((map_mul r _ _).symm.trans
      ((congrArg r (Subtype.ext (inv_mul_cancel₀ fun e => by simp [e] at v))).trans (map_one r)))⟩⟩
  obtain ⟨Λ, n⟩ := linear_map_alg_hom_ne_zero_of_finset_lem (k := k) ((aux_sym_5555 _ _).1 u)
  choose l q e using fun i => (Λ (r (a i))).2
  refine ⟨fun i => ⟨l i, q i⟩, fun i => (l i).2, (aux_sym_5555 l ξ).2 (by simp only [e]; exact n), fun η s t => (aux_sym_5555 _ _).2 fun z => (aux_sym_5555 l η).1 t ?_⟩
  have := congrArg (fun y => (Λ y).1) z
  simp only [map_sum, map_zero, AddSubmonoidClass.coe_finset_sum] at this
  refine (Finset.sum_congr rfl fun i _ => ?_).trans this
  rw [smul_eq_mul, smul_eq_mul, mul_comm, mul_comm (r (a i)), e]
  exact (congrArg Subtype.val (Λ.map_smul ⟨r (η i), η i, s i, rfl⟩ _)).symm
theorem coeff_sum_eq_of_complex_lem_6 [Fintype ι] {a : ι → ℂ} {b : ι → T.R} (h : aux_sym_10576 j H) (e : ∀ x, H x = ∑ i, a i * T.ev x (b i)) (x : T.X) :
    H x = ∑ i, a i * T.ev x ((T.aux_sym_9676 (b i)).coeff j) := by
  have := Polynomial.eq_of_infinite_eval_eq (.monomial j (H x)) (∑ i, .C (a i) * (T.aux_sym_9676 (b i)).map (T.ev x : T.R →+* ℂ))
    ((Set.finite_singleton 0).infinite_compl.mono fun s (z : s ≠ 0) => by
      have := (h (.mk0 s z) x).symm.trans (e _)
      simp only [← ring_hom_complex_eq_lem_5, Units.val_mk0] at this
      simpa [Polynomial.eval_finset_sum, Polynomial.eval_map, mul_comm] using this)
  simpa using congrArg (·.coeff j) this
def aux_sym_8737 (V : ValuationSubring ℂ) : Subring (ℂ × ℂ) where
  carrier := {p | p.1 ∈ V ∧ p.2 ∈ V ∧ V.valuation (p.1 - p.2) < 1}
  one_mem' := ⟨one_mem V, one_mem V, by simp⟩
  zero_mem' := ⟨zero_mem V, zero_mem V, by simp⟩
  add_mem' a b := ⟨add_mem a.1 b.1, add_mem a.2.1 b.2.1, by
    rw [Prod.fst_add, Prod.snd_add, add_sub_add_comm]; exact V.valuation.map_add_lt a.2.2 b.2.2⟩
  neg_mem' a := ⟨neg_mem a.1, neg_mem a.2.1, by rw [Prod.fst_neg, Prod.snd_neg, neg_sub_neg, Valuation.map_sub_swap]; exact a.2.2⟩
  mul_mem' := fun {p q} a b => ⟨mul_mem a.1 b.1, mul_mem a.2.1 b.2.1, by
    rw [Prod.fst_mul, Prod.snd_mul, show p.1 * q.1 - p.2 * q.2 = p.1 * (q.1 - q.2) + q.2 * (p.1 - p.2) by ring]
    exact V.valuation.map_add_lt ((map_mul _ _ _).trans_lt ((mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 a.1)).trans_lt b.2.2))
      ((map_mul _ _ _).trans_lt ((mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 b.2.1)).trans_lt a.2.2))⟩
section
variable {a a' b b' : ℂ}
theorem aux_sym_436 (u : V.valuation a = 1) : a ≠ 0 := fun z => by simp [z] at u
theorem aux_lem_7351 (u : V.valuation a = 1) : a ∈ V := (V.valuation_le_one_iff _).1 u.le
theorem aux_eq_lem_15989 (h : a ∈ V) (k : b ∈ V) (u : V.valuation (a * b) = 1) : V.valuation a = 1 ∧ V.valuation b = 1 :=
  (IsUnit.mul_iff.1 ((V.valuation_eq_one_iff (⟨a, h⟩ * ⟨b, k⟩)).2 u)).imp (V.valuation_eq_one_iff _).1 (V.valuation_eq_one_iff _).1
theorem aux_mem_lem_2431 (h : a ∈ V) : (a, a) ∈ aux_sym_8737 V := ⟨h, h, by simp⟩
theorem aux_eq_lem_2708 (h : (a, a') ∈ aux_sym_8737 V) (u : V.valuation a = 1) : V.valuation a' = 1 :=
  (V.valuation.map_eq_of_sub_lt ((V.valuation.map_sub_swap _ _).trans_lt (h.2.2.trans_eq u.symm))).trans u
theorem aux_mem_lem_1007 (h : (a, a') ∈ aux_sym_8737 V) (u : V.valuation a = 1) : (a⁻¹, a'⁻¹) ∈ aux_sym_8737 V := ⟨inv_mem' V u.not_lt, inv_mem' V (aux_eq_lem_2708 h u).not_lt, by
  rw [inv_sub_inv (aux_sym_436 u) (aux_sym_436 (aux_eq_lem_2708 h u)), map_div₀, map_mul, u, aux_eq_lem_2708 h u, one_mul, div_one, Valuation.map_sub_swap]; exact h.2.2⟩
theorem aux_mem_lem_2763 (h : (a, a') ∈ aux_sym_8737 V) (u : V.valuation a = 1) (k : (a * b, a' * b') ∈ aux_sym_8737 V) : (b, b') ∈ aux_sym_8737 V := by
  simpa [aux_sym_436 u, aux_sym_436 (aux_eq_lem_2708 h u)] using mul_mem (aux_mem_lem_1007 h u) k
end
theorem eq_of_complex_lem_220 {f} (h : T.aux_sym_235 j f) (s : ℂˣ) (x : T.X) : T.ev (s • x) f = s.1 ^ j * T.ev x f := h s x
theorem aux_decl_168 (R : Type) [CommRing R] (I : Fin j → ι) : (∏ l, X (I l) : MvPolynomial ι R).IsHomogeneous j := by
  simpa using IsHomogeneous.prod Finset.univ (fun l => X (I l)) (fun _ => 1) fun _ _ => isHomogeneous_X R _
def aux_sym_9551 (x x' : T.X) : T.R →+* ℂ × ℂ := (T.ev x : T.R →+* ℂ).prod (T.ev x')
theorem aux_mem_lem_2293 (h : m.aux_sym_2711 V A x x') {f} (k : f ∈ m.B V A) : (T.ev x f, T.ev x' f) ∈ aux_sym_8737 V := ⟨aux_mem_lem_769 h.1.1 k, aux_mem_lem_769 h.2.1.1 k, h.2.2 f k⟩
theorem aux_lem_15925 (a : m.aux_sym_3628 V x) (b : m.aux_sym_3628 V x') (h : ∀ j, ∀ f ∈ m.B V A, T.aux_sym_235 j f → (T.ev x f, T.ev x' f) ∈ aux_sym_8737 V) : m.aux_sym_2711 V A x x' :=
  ⟨a, b, fun f k => (show f ∈ (aux_sym_8737 V).comap (aux_sym_9551 x x') by
    rw [← eval_eq_lem_118 f, Polynomial.eval_eq_sum_range]
    exact sum_mem fun j _ => mul_mem (h j _ (coeff_mem_lem_5 k j) (coeff_lem_24 f j)) (pow_mem (one_mem _) _)).2.2⟩
theorem of_complex_lem_11 (h : m.aux_sym_2711 V A x x') {t t' : ℂˣ} (c : (t.1, t'.1) ∈ aux_sym_8737 V) (u : V.valuation t.1 = 1) : m.aux_sym_2711 V A (t • x) (t' • x') :=
  aux_lem_15925 (h.1.aux_sym_303 u) (h.2.1.aux_sym_303 (aux_eq_lem_2708 c u)) fun j f k d => by
    rw [eq_of_complex_lem_220 d, eq_of_complex_lem_220 d]; exact mul_mem (pow_mem c j) (aux_mem_lem_2293 h k)
theorem aux_lem_7756 {B : Subgroup T.G} (l : B ≤ A) (h : m.aux_sym_2711 V B x x') : m.aux_sym_2711 V A x x' :=
  ⟨h.1, h.2.1, fun f k => h.2.2 f (m.aux_sym_7997.2 ⟨fun g a => (m.aux_sym_7997.1 k).1 g (l a), (m.aux_sym_7997.1 k).2⟩)⟩
theorem aux_eq_lem_11235 (a : m.aux_sym_3628 V x) : ∃ i, V.valuation (T.ev x (m.z i)) = 1 := let ⟨_, k, u⟩ := (aux_iff_lem_218.1 a).2; (aux_decl_429 k).imp u
theorem aux_eq_lem_15914 {f} (h : f ∈ T.aux_sym_35 A) {g} (a : g ∈ A) (x : T.X) : T.ev (g • x) f = T.ev x f := by rw [← T.aux_sym_2867 g f x, h g a]
theorem sum_lem_142 [Fintype ι] (c : ι → aux_sym_4014) {g : ι → T.R} (h : ∀ i, T.aux_sym_235 j (g i)) : T.aux_sym_235 j (∑ i, c i • g i) := fun s x => by
  simp only [map_sum, map_smul, fun i => h i s x, Finset.mul_sum, mul_smul_comm]
structure AuxNs34 (m : T.aux_sym_6412) (V : ValuationSubring ℂ) (p : ℕ) (A : Subgroup T.G) : Prop where
  aux_sym_1573 : AuxNs64.AuxStruct77 m V p
  op : A ∈ T.Op
  le : A ≤ m.Γ
  aux_sym_4369 : m.aux_sym_9612 V A
structure aux_sym_6047 (m : T.aux_sym_6412) (V : ValuationSubring ℂ) (A : Subgroup T.G) (u : T.R) (F : T.X → ℂ) : Prop where
  mem : u ∈ m.A V ⊤ ∧ ∃ w, T.aux_sym_235 w u
  lq : ∃ (ι : Type) (_ : Finite ι) (y : ι → T.R), aux_sym_10140 y u F
  hm : aux_sym_10576 0 F
  inv : ∀ g ∈ A, ∀ x, T.ev x u ≠ 0 → F (g • x) = F x
  aux_sym_2926 : ∀ x, m.aux_sym_3628 V x → V.valuation (T.ev x u) = 1 → F x ∈ V
variable {p : ℕ} {u : T.R} (aux_sym_2620 : complexSumDef_27) (l : AuxNs34 m V p A) (h : aux_sym_6047 m V A u F) (a : m.aux_sym_3628 V x) (b : V.valuation (T.ev x u) = 1)
include aux_sym_2620 l h a b
theorem aux_sym_110 : ∃ s ∈ m.A V ⊤, V.valuation (T.ev x s) = 1 ∧ ∃ (i j r : ℕ) (c : Fin r → V) (f : Fin r → m.B V A), T.aux_sym_235 i s ∧
    (∀ i, T.aux_sym_235 j (f i)) ∧ ∀ x, T.ev x s * F x = ∑ i, (c i).1 * T.ev x (f i) := by
  obtain ⟨c, k, v⟩ := a.2
  obtain ⟨ι, _, y, q⟩ := h.lq
  obtain ⟨n, e⟩ := aux_sym_229 q k
  obtain ⟨w, d⟩ := h.mem.2
  have s := pow_mem (mul_mem (m.aux_mem_lem_1651 V c) h.mem.1) (n + 1)
  obtain ⟨r, c', f, fx, e⟩ := complex_sum_eq_lem_24 (A := A) e fun g t x => by
    rw [aux_eq_lem_15914 (m.aux_mem_lem_2490 s) (l.le t)]
    by_cases z : T.ev x u = 0
    · simp [z]
    · rw [h.inv g t x z]
  obtain ⟨N, r, c', f, e'⟩ := aux_sym_2620 T m V p l.aux_sym_1573 A l.op l.le l.aux_sym_4369 u h.mem.1 ⟨x, a, b⟩ r c' f fx
    (fun x i _ z => e x ▸ mul_mem (m.aux_mem_lem_930 i.1 _ s) (h.aux_sym_2926 x i z)) c k
  have d' := aux_lem_10103 (aux_lem_17953 (m.aux_lem_1806 c) N) (aux_lem_17953 (aux_lem_10103 (m.aux_lem_1806 c) d) (n + 1))
  exact ⟨_, mul_mem (pow_mem (m.aux_mem_lem_1651 V c) N) s, by simp [v, b], _, _, r, c', fun i => ⟨_, coeff_mem_lem_5 (f i).2 _⟩, d', fun i => coeff_lem_24 _ _,
    coeff_sum_eq_of_complex_lem_6 (H := fun x => T.ev x _ * F x) (fun t x => by simp only [eq_of_complex_lem_220 d', h.hm t x, pow_zero, one_mul]; exact mul_assoc _ _ _) fun x => by
      rw [← e', ← e, map_mul, map_pow, mul_assoc]⟩
theorem aux_mem_lem_1966 (k : m.aux_sym_2711 V A x x') : (F x, F x') ∈ aux_sym_8737 V := by
  obtain ⟨s, q, v, -, -, r, c, f, -, -, e⟩ := aux_sym_110 aux_sym_2620 l h a b
  refine aux_mem_lem_2763 (aux_mem_lem_2293 k (m.aux_le_lem_1756 l.le q)) v ?_
  rw [e, e, prod_mk_sum]
  exact sum_mem fun i _ => mul_mem (aux_mem_lem_2431 (c i).2) (aux_mem_lem_2293 k (f i).2)
theorem aux_eq_lem_3218 (k : V.valuation (F x) = 1) : ∃ j, ∃ f ∈ m.B V A, T.aux_sym_235 j f ∧ V.valuation (T.ev x f) = 1 ∧ ∀ x', m.aux_sym_3628 V x' →
    m.AuxNs243 aux_sym_4014 x' → V.valuation (T.ev x' f) = 1 → V.valuation (T.ev x' u) = 1 ∧ V.valuation (F x') = 1 := by
  obtain ⟨s, q, v, i, j, r, c, f, -, d', e⟩ := aux_sym_110 aux_sym_2620 l h a b
  obtain ⟨w, d⟩ := h.mem.2
  obtain ⟨c', aux_sym_7635, aux_sym_4725, aux_sym_5959⟩ := aux_sym_81 c (fun i => ⟨_, aux_mem_lem_769 a.1 (f i).2⟩) (by rw [← e, map_mul, v, k, one_mul])
  have t : ∑ i, c' i • (f i).1 ∈ m.B V A := sum_mem fun i _ => Algebra.smul_def (c' i) (f i).1 ▸ mul_mem (m.aux_le_lem_1756 l.le (m.aux_sym_3826 (aux_sym_7635 i))) (f i).2
  have ev : ∀ x, T.ev x (∑ i, c' i • (f i).1) = ∑ i, (c' i).1 * T.ev x (f i) := fun x => by simp [Algebra.smul_def]
  refine ⟨_, _, mul_mem (m.aux_le_lem_1756 l.le h.mem.1) t, aux_lem_10103 d (sum_lem_142 c' d'), by rw [map_mul, map_mul, b, ev, aux_sym_4725, one_mul], fun x' a' r' v' => ?_⟩
  obtain ⟨v1, v2⟩ := aux_eq_lem_15989 (m.aux_mem_lem_930 a'.1 _ h.mem.1) (aux_mem_lem_769 a'.1 t) ((congrArg _ (map_mul _ _ _)).symm.trans v')
  exact ⟨v1, (aux_eq_lem_15989 (m.aux_mem_lem_930 a'.1 _ q) (h.aux_sym_2926 x' a' v1) ((congrArg _ (e x')).trans (aux_sym_5959 (fun i => ⟨_, aux_mem_lem_769 a'.1 (f i).2⟩)
    (fun i => mem_algebraicClosure_iff.2 (aux_lem_29301 r' _)) (ev x' ▸ v2)))).2⟩

end aux_sym_6671.aux_sym_67.B
