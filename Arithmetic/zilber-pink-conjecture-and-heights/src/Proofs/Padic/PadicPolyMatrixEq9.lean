import Proofs.Matrix.MatrixSubmoduleRingHomEq10
import Proofs.NumberField.NumberFieldPadicMvpolyLe
import Proofs.Padic.PadicPolyMatrixLe2
import Proofs.Polynomial.PolyMatrixSubmoduleEq17
import Proofs.Matrix.MatrixSubmoduleLinearMapMem3

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_3065.aux_sym_2249
open Matrix aux_sym_6671.L aux_sym_6671.E.AuxNs4262 Module Filter
open aux_sym_7836 (AuxNs5604 aux_sym_3395 aux_sym_10647 AuxNs34)
open E (AuxStruct297 aux_sym_274 aux_sym_2561)
open aux_sym_2639 hiding aux_sym_360 AuxStruct27 AuxNs4126
open aux_sym_6929 (aux_sym_360 aux_sym_10453)
open aux_sym_10278 (aux_sym_9701)
open A (aux_sym_8874 norm_le_lem_24 norm_iff_lem_30 aux_sym_472 aux_iff_lem_794 aux_sym_3742 aux_sym_6326)
variable {n l p : ℕ} [Fact l.Prime] {L : MatrixSumStruct n} {κ : ℚ_[l] →+* ℂ} {e g₀ ω : aux_sym_5046 n ℂ} {g g' W : aux_sym_5046 n ℚ_[l]} {U : aux_sym_5898 n}
  {a b : aux_sym_3583 n ℚ_[l]} {𝔰 h_step_20353 h_step_35273 : aux_sym_6650 n ℂ}

theorem aux_sym_5119 (x : aux_sym_3583 n ℚ) : κ ∘ aux_sym_9275 x = aux_sym_135 (aux_sym_8218 x) := funext fun i => (map_ratCast κ _).trans (Complex.ofReal_ratCast _).symm
theorem aux_lem_126 (A : aux_sym_5046 n ℚ_[l]) (x : aux_sym_3583 n ℚ_[l]) : κ ∘ (A *ᵥ x) = A.map κ *ᵥ (κ ∘ x) := (aux_eq_lem_2050 κ A x).symm
theorem aux_eq_lem_2917 (c : ℚ_[l]) (x : aux_sym_3583 n ℚ_[l]) : κ ∘ (c • x) = κ c • κ ∘ x := funext fun i => map_mul κ _ _
theorem aux_sym_1932 (x y : aux_sym_3583 n ℚ_[l]) : κ ∘ (x + y) = κ ∘ x + κ ∘ y := funext fun i => map_add κ _ _
theorem complex_eq_lem_470 (x y : aux_sym_3583 n ℚ_[l]) : κ ∘ (ad L ℚ_[l] x *ᵥ y) = ad L ℂ (κ ∘ x) *ᵥ (κ ∘ y) := (aux_lem_126 _ _).trans (congrArg (· *ᵥ _) (aux_eq_lem_10227 κ x))
theorem aux_sym_5270 : κ ∘ a = 0 ↔ a = 0 := funext_iff.trans ((forall_congr' fun _ => map_eq_zero κ).trans funext_iff.symm)
theorem aux_sym_3727 (A : aux_sym_5046 n ℚ) (x : aux_sym_3583 n ℚ) : (aux_sym_274 A : aux_sym_5046 n ℚ_[l]) *ᵥ aux_sym_9275 x = aux_sym_9275 (A *ᵥ x) := aux_eq_lem_2050 (Rat.castHom ℚ_[l]) A x
theorem aux_sym_6683 (x : aux_sym_3583 n ℚ) : ad L ℚ_[l] (aux_sym_9275 x) = aux_sym_274 (ad L ℚ x) := (aux_eq_lem_10227 (Rat.castHom ℚ_[l]) x).symm
theorem mem_of_submodule_complex_lem_5 {T : Set (aux_sym_3583 n ℚ_[l])} (S : aux_sym_6650 n ℂ) (h : ∀ x ∈ T, κ ∘ x ∈ S) (m : a ∈ Submodule.span ℚ_[l] T) : κ ∘ a ∈ S :=
  Submodule.span_induction h ((aux_sym_5270 (κ := κ)).2 rfl ▸ zero_mem S) (fun x y _ _ u v => aux_sym_1932 (κ := κ) x y ▸ add_mem u v)
    (fun c x _ u => aux_eq_lem_2917 (κ := κ) c x ▸ S.smul_mem _ u) m
theorem aux_mem_lem_223 (m : a ∈ aux_sym_1211 l U) : κ ∘ a ∈ aux_sym_13 U := mem_of_submodule_complex_lem_5 _ (by rintro _ ⟨x, u, rfl⟩; exact Submodule.subset_span ⟨x, u, (aux_sym_5119 x).symm⟩) m
theorem linear_map_iff_lem_7 : a ∈ aux_sym_1211 l U ↔ ∀ φ : ℚ_[l] →ₗ[ℚ] ℚ, φ ∘ a ∈ U := E7.submodule_linear_map_iff_lem_2
theorem aux_mem_lem_783 {x : aux_sym_3583 n ℚ} (m : x ∈ U) : aux_sym_9275 x ∈ aux_sym_1211 l U := Submodule.subset_span ⟨x, m, rfl⟩
theorem aux_le_lem_10121 {S : aux_sym_6650 n ℚ_[l]} (h : ∀ x ∈ U, aux_sym_9275 x ∈ S) : aux_sym_1211 l U ≤ S := Submodule.span_le.2 (Set.image_subset_iff.2 h)
theorem aux_mem_lem_355 {A : aux_sym_5046 n ℚ} (h : ∀ x ∈ U, A *ᵥ x ∈ U) : aux_sym_274 A ∈ aux_sym_472 (aux_sym_1211 l U) :=
  aux_le_lem_10121 (S := (aux_sym_1211 l U).comap (aux_sym_274 A).mulVecLin) fun x m => by rw [Submodule.mem_comap, mulVecLin_apply, aux_sym_3727]; exact aux_mem_lem_783 (h x m)
theorem finrank_eq_lem_8 : finrank ℚ_[l] (aux_sym_1211 l U) = finrank ℚ U := by
  have b := finBasis ℚ U
  have i : LinearIndependent ℚ_[l] fun j => algebraMap ℚ ℚ_[l] ∘ (U.subtype ∘ b) j := linearIndependent_algebraMap_comp_iff.2
    (b.linearIndependent.map' U.subtype U.ker_subtype)
  rw [← Fintype.card_fin (finrank ℚ U), ← finrank_span_eq_card i, le_antisymm (aux_le_lem_10121 fun x m => ?_)
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => show algebraMap ℚ ℚ_[l] ∘ (U.subtype ∘ b) j ∈ aux_sym_1211 l U from aux_mem_lem_783 (b j).2))]
  refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun j => b.repr ⟨x, m⟩ j, funext fun i => ?_⟩
  have := congrArg (fun y : U => ((y.1 i : ℚ) : ℚ_[l])) (b.sum_repr ⟨x, m⟩)
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul] at this ⊢
  exact this
theorem aux_sym_5690 (A : aux_sym_5046 n ℤ) : ‖(aux_sym_274 (aux_sym_3395 A) : aux_sym_5046 n ℚ_[l])‖ ≤ 1 := (aux_sym_10707 zero_le_one).2 fun i j => by
  simpa [aux_sym_274, aux_sym_3395] using Padic.norm_int_le_one (A i j)
theorem norm_le_lem_298 {N M : ℕ} (h : N ∣ M) : ‖(M : ℚ_[l])‖ ≤ ‖(N : ℚ_[l])‖ := by
  obtain ⟨c, rfl⟩ := h
  rw [Nat.cast_mul, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ c)
theorem norm_le_lem_229 {j M : ℕ} (h : l ^ j ∣ M) : ‖(M : ℚ_[l])‖ ≤ ‖(l : ℚ_[l])‖ ^ j := by simpa using norm_le_lem_298 (l := l) h
theorem norm_le_lem_183 (h : aux_sym_5717 L g) : ‖g‖ ≤ 1 ∧ ‖g⁻¹‖ ≤ 1 := ⟨(aux_sym_8874 zero_le_one).1 h.2.1, (aux_sym_8874 zero_le_one).1 h.2.2⟩
theorem aux_lem_17792 (h : aux_sym_5717 L g) : aux_sym_5717 L g⁻¹ := norm_iff_lem_30.2 ⟨aux_sym_10576.aux_decl_130 h.1.2 (aux_sym_6996 h.1.1).1, (norm_le_lem_183 h).2, g, (aux_sym_6996 h.1.1).2, (norm_le_lem_183 h).1⟩
theorem aux_lem_15787 (h : aux_sym_5717 L g) (h' : aux_sym_5717 L g') : aux_sym_5717 L (g * g') := norm_iff_lem_30.2 ⟨aux_sym_10576.mul h.1.2 h'.1.2, (aux_sym_1545 (norm_le_lem_183 h).1 _).trans (norm_le_lem_183 h').1,
  g'⁻¹ * g⁻¹, by rw [mul_assoc, ← mul_assoc g', (aux_sym_6996 h'.1.1).1, one_mul, (aux_sym_6996 h.1.1).1], (aux_sym_1545 (norm_le_lem_183 h').2 _).trans (norm_le_lem_183 h).2⟩
variable (κ e) in
def aux_sym_3010 : Subalgebra ℚ_[l] (aux_sym_5046 n ℚ_[l]) where
  carrier := {A | Commute (κ.mapMatrix A) e}
  mul_mem' u v := by show Commute _ e; rw [map_mul]; exact Commute.mul_left u v
  add_mem' u v := by show Commute _ e; rw [map_add]; exact Commute.add_left u v
  algebraMap_mem' c := by
    show Commute _ e
    rw [show κ.mapMatrix (algebraMap _ (aux_sym_5046 n ℚ_[l]) c) = algebraMap _ _ (κ c) from diagonal_map (map_zero κ)]
    exact Algebra.commutes _ _
variable (L κ e) in
def AuxStruct77 (g : aux_sym_5046 n ℚ_[l]) : Prop := aux_sym_5717 L g ∧ g ∈ aux_sym_3010 κ e
theorem AuxStruct77.aux_sym_9766 (h : AuxStruct77 L κ e g) : aux_sym_10419 L e (g.map κ) := aux_lem_12968 (h.1.1.1.map κ.mapMatrix) h.2 (of_ring_hom_lem_115 κ h.1.1.2)
theorem AuxStruct77.mul (h : AuxStruct77 L κ e g) (h' : AuxStruct77 L κ e g') : AuxStruct77 L κ e (g * g') := ⟨aux_lem_15787 h.1 h'.1, mul_mem h.2 h'.2⟩
theorem aux_lem_25977 (h : IsUnit g) : g⁻¹.map κ = (g.map κ)⁻¹ :=
  (inv_eq_right_inv ((map_mul κ.mapMatrix _ _).symm.trans ((congrArg _ (aux_sym_6996 h).1).trans (map_one _)))).symm
theorem AuxStruct77.aux_decl_130 (h : AuxStruct77 L κ e g) : AuxStruct77 L κ e g⁻¹ := ⟨aux_lem_17792 h.1, show Commute (g⁻¹.map κ) e from aux_lem_25977 (κ := κ) h.1.1.1 ▸ (aux_lem_11732 h.aux_sym_9766).2.1⟩
theorem AuxStruct77.aux_sym_9570 (aux_sym_4826 : auxDef_146) (h : AuxStruct77 L κ e g) (h' : AuxStruct77 L κ e g') (d : ‖g - g'‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) : (g * g'⁻¹).map κ ∈ AuxNs2478 L e :=
  Submonoid.subset_closure ⟨(h.mul h'.aux_decl_130).aux_sym_9766, (aux_sym_4826 n).1 l κ _ ((aux_sym_8874 (by positivity)).2 (by
    rw [← (aux_sym_6996 h'.1.1.1).1, ← sub_mul]; exact (aux_sym_10648 (norm_le_lem_183 h'.1).2 _).trans d))⟩
theorem aux_lem_20997 {V : aux_sym_6650 n ℚ_[l]} (h : aux_sym_4774 L V g) (c : ∀ b ∈ V, ad L ℚ_[l] b ∈ aux_sym_3010 κ e) : AuxStruct77 L κ e g :=
  let ⟨v, p, q, r⟩ := A.norm_le_lem_54 h
  ⟨norm_iff_lem_30.2 ⟨h.1, q, v, p, r⟩, by simpa using add_mem (show _ ∈ aux_sym_3010 κ e from NonUnitalAlgebra.adjoin_le
    (S := (aux_sym_3010 κ e).toNonUnitalSubalgebra) (Set.image_subset_iff.2 c) h.2.2) (one_mem _)⟩
theorem aux_sym_862 (pp : p.Prime) (aux_sym_838 : 3 < p) {N : ℕ} (h : ¬ p ∣ N) : AuxNs34 p (3 * N) :=
  ⟨Nat.mul_pos three_pos (Nat.pos_of_ne_zero fun z => h (z ▸ dvd_zero p)), dvd_mul_right _ _,
    Nat.Coprime.mul_left ((Nat.coprime_primes Nat.prime_three pp).2 aux_sym_838.ne) (pp.coprime_iff_not_dvd.2 h).symm⟩
theorem aux_mem_lem_996 {w : ℕ → aux_sym_5527 n} (h : aux_sym_1633 p w W) (pp : p.Prime) (aux_sym_838 : 3 < p) (ne : l ≠ p) (S : Subalgebra ℚ_[l] (aux_sym_5046 n ℚ_[l]))
    (k : ∀ M, AuxNs34 p M → aux_sym_274 (aux_sym_3395 (w M).1) ∈ S) : W ∈ S :=
  S.toSubmodule.closed_of_finiteDimensional.closure_subset (Metric.mem_closure_iff.2 fun ε e => by
    obtain ⟨j, hj⟩ := (aux_decl_442 (l := l) 1 e).exists
    have lv := aux_sym_862 pp aux_sym_838 fun d : p ∣ l ^ j => ne ((Nat.prime_dvd_prime_iff_eq pp Fact.out).1 (pp.dvd_of_dvd_pow d)).symm
    exact ⟨_, k _ lv, (dist_eq_norm _ _).trans_lt ((((aux_sym_8874 (norm_nonneg _)).1 (h _ lv)).trans (norm_le_lem_229 (dvd_mul_left _ _))).trans_lt
      (by rwa [mul_one] at hj))⟩)
theorem aux_lem_19013 {v : aux_sym_360 l} {τ : aux_sym_5908} (d : v.AuxNs399 τ) (c : aux_sym_7490 L e 𝔰) (c₂ : aux_sym_7490 L e h_step_35273) (k : aux_sym_10419 L e g₀) (m : aux_sym_9790 L e 𝔰 h_step_20353 τ ω g₀)
    (h : AuxStruct77 L v.κ e g) (le : h_step_35273 ≤ h_step_20353.map (g.map v.κ).mulVecLin) : aux_sym_9790 L e 𝔰 h_step_35273 τ ω (g.map v.κ * g₀) :=
  ⟨aux_eq_lem_11712 c c₂ (aux_lem_10365 h.aux_sym_9766 k) (by rwa [map_mul', m.1]), fun ν u => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← m.2 ν u]
    exact funext fun i => by simp only [Function.comp, mulVec, dotProduct, map_sum, map_mul, map_apply, show ∀ a, τ (v.κ a) = v.κ a from d]⟩
theorem le_of_complex_lem_51 {S : aux_sym_6650 n ℂ} (h : ∀ x ∈ U, e *ᵥ aux_sym_135 (aux_sym_8218 x) ∈ S) : aux_sym_4369 e U ≤ S :=
  Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 (Set.image_subset_iff.2 h))
theorem aux_eq_zero_lem_641 (h : aux_sym_5128 L g a) (f : g *ᵥ b = b) : ad L ℚ_[l] a *ᵥ b = 0 := by
  obtain ⟨m, -, t⟩ := h
  have k : ∀ j : ℕ, g ^ j *ᵥ b = b := fun j => j.rec (by simp) fun j i => by rw [pow_succ, ← mulVec_mulVec, f, i]
  exact tendsto_nhds_unique (((A.aux_lem_22542 b).tendsto _).comp t) (tendsto_const_nhds.congr fun j => by
    simp only [Function.comp, smul_mulVec, sub_mulVec, k, one_mulVec, sub_self, smul_zero])
variable {D : AuxStruct54} {𝔱 V : aux_sym_5898 D.n} {N d E : ℕ} {z t : aux_sym_3583 D.n ℤ} {f : Polynomial ℤ} {C : D.AuxNs171} {k : AuxStruct297} {y x : aux_sym_3583 D.n ℝ}
theorem aux_sym_2826 (h : aux_sym_3156 D 𝔱 N z f d) : aux_sym_6806 D.L (aux_sym_9275 (aux_sym_7755 z)) = aux_sym_1211 l 𝔱 := le_antisymm (fun b m => linear_map_iff_lem_7.2 fun φ => (h.ker _).1.2
  ((E7.aux_eq_lem_13155 φ _ b).symm.trans ((congrArg (φ ∘ ·) ((congrArg (· *ᵥ b) (aux_sym_6683 _)).symm.trans m)).trans (funext fun _ => map_zero φ))))
  (aux_le_lem_10121 fun x m => A.aux_iff_lem_1028.2 (by rw [aux_sym_6683, aux_sym_3727, (h.ker x).1.1 m]; exact funext fun _ => Rat.cast_zero))
variable {v : AuxNs5604 p} {w : ℕ → aux_sym_5527 D.n} {δ₀ : aux_sym_5046 D.n ℚ} {e : aux_sym_5046 D.n ℂ}
theorem tor (ta : aux_sym_9778) (D : AuxStruct54) : ∃ c, ∀ {C : D.AuxNs171} {y V t p} {v : AuxNs5604 p} {E x w 𝔱 δ₀}, auxDef_5209 C y V t v E x w 𝔱 δ₀ →
    𝔱 ≤ aux_sym_251 D V ⊔ D.aux_sym_5619 V ∧ ∃ N z f d, N ≤ (E + 2) ^ c ∧ aux_sym_3156 D 𝔱 N z f d := (ta D).imp fun c h _ _ _ _ _ _ _ _ _ _ _ ⟨_, _, _, _, _, _, _, k, s⟩ =>
  let ⟨N, p, q⟩ := k.reg.2
  let ⟨z, f, d, u⟩ := h _ _ _ N k.tor.1 (Submodule.ext fun b => aux_iff_lem_1823.trans (k.tor.2.1 b).symm) k.reg.1 q k.tor.2.2
  ⟨s.2.1.trans (sup_le_sup_left inf_le_left _), _, z, f, d, Nat.pow_le_pow_left (by omega) _, u⟩
theorem aux_decl_367 (aux_sym_3262 : primeDef_80) (st : auxDef_11148) (aux_sym_10007 : aux_sym_8992) (R : AuxNs6127 C k y) {σ : aux_sym_2949 k} (G : aux_sym_11009 D y V t N) (aux_sym_1372 : aux_sym_2561 D (aux_sym_251 D V)) (F : aux_sym_1505 D V e)
    (s : v.σ = σ) (h : auxDef_5209 C y V t v E x w 𝔱 δ₀) (ne : l ≠ p) (κ : ℚ_[l] →+* ℂ) : ∃ W, aux_sym_1633 p w W ∧ AuxStruct77 D.L κ e W ∧
      W ∈ aux_sym_472 (aux_sym_1211 l (aux_sym_251 D V)) ∧ (∀ a ∈ 𝔱, R.ϱ l σ *ᵥ W *ᵥ aux_sym_9275 a = W *ᵥ aux_sym_9275 a) ∧ ∀ M, AuxNs34 p M → AuxStruct77 D.L κ e (aux_sym_274 (aux_sym_3395 (w M).1)) ∧
        (l ^ 2 ∣ M → ‖W - aux_sym_274 (aux_sym_3395 (w M).1)‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) := by
  obtain ⟨aux_sym_838, r₀, γ, c, e', δ, m, k, u⟩ := h
  obtain ⟨W, aux_sym_3055, aux_sym_2416, -, -, aux_sym_9490⟩ := aux_sym_3262 D C _ y R σ p v r₀ γ c E e' x w 𝔱 δ₀ δ aux_sym_838 (s ▸ m) k l ne
  have hm := fun M q => ((aux_lem_8125 D 3).2 _ (((aux_lem_8125 D 3).1 _).1 (k.aux_sym_6375 M q).1).1).2.2.1
  have h1 : ∀ M, AuxNs34 p M → ∀ a ∈ aux_sym_251 D V, aux_sym_3395 (w M).1 *ᵥ a ∈ aux_sym_251 D V := fun M q => by
    rw [← ((aux_sym_10007 D).choose_spec y V t N G aux_sym_1372).2.2.1]
    refine (Submodule.span_le (p := (D.aux_sym_1508 _).comap (aux_sym_3395 (w M).1).mulVecLin)).2 ?_
    rintro _ ⟨a, i, b, j, rfl⟩
    exact Submodule.subset_span ⟨_, (u.2.2.1 M q).2 a i, _, (u.2.2.1 M q).2 b j, aux_sym_10576.aux_sym_1028 (hm M q) a b⟩
  have h2 : ∀ M, AuxNs34 p M → AuxStruct77 D.L κ e (aux_sym_274 (aux_sym_3395 (w M).1)) := fun M q => ⟨norm_iff_lem_30.2 ⟨of_ring_hom_lem_115 (Rat.castHom ℚ_[l]) (hm M q), aux_sym_5690 _, _,
    (map_mul (aux_decl_38 ℚ_[l]) _ _).symm.trans ((congrArg _ (aux_eq_lem_10532 (w M)).1).trans (map_one _)), aux_sym_5690 _⟩, show Commute (Matrix.map _ κ) e by
      rw [B.eq_of_ring_hom_prime_lem_2]; exact ((st D V y G.aux_sym_3986.1.1).2.2 e F).2.2.2.2.2 _ (k.aux_sym_6375 M q).1 (h1 M q)⟩
  exact ⟨W, aux_sym_3055, ⟨aux_sym_2416, aux_mem_lem_996 aux_sym_3055 v.hp.1 aux_sym_838 ne _ fun M q => (h2 M q).2⟩, aux_mem_lem_996 aux_sym_3055 v.hp.1 aux_sym_838 ne _ fun M q => aux_mem_lem_355 (h1 M q), aux_sym_9490,
    fun M q => ⟨h2 M q, fun d => ((aux_sym_8874 (norm_nonneg _)).1 (aux_sym_3055 M q)).trans (norm_le_lem_229 d)⟩⟩
theorem fin (aux_sym_1282 : auxDef_13874) {𝔰 h_step_12987 : aux_sym_6650 D.n ℂ} {K : AuxStruct297} {a a' : aux_sym_5046 D.n ℂ} {s : Finset (aux_sym_5046 D.n ℂ)} (aux_sym_10448 : aux_sym_10453 D.L e) (c : aux_sym_7490 D.L e 𝔰)
    (aux_sym_5928 : ∀ ω ∈ aux_sym_3053 D.L e 𝔰, ∃ ω' ∈ s, ∀ b ∈ 𝔰, ω *ᵥ b = ω' *ᵥ b) (h : ∀ ω ∈ s, aux_sym_10419 D.L e a ∧ aux_sym_10419 D.L e a' ∧ ∃ τ ∈ aux_sym_2949 K, ∃ g ∈ AuxNs2478 D.L e,
      aux_sym_9790 D.L e 𝔰 h_step_12987 τ ω (a' * g * a)) : aux_decl_960 D.L e h_step_12987 K :=
  let ⟨_, m, _⟩ := aux_sym_5928 1 (one_mem (submoduleSubgroupComplexDef_2 D.L e 𝔰))
  (aux_sym_1282 _).elim fun _ j => j _ e 𝔰 (det_ne_zero_lem_7 D.mem) aux_sym_10448 c h_step_12987 K a a' (h _ m).1 (h _ m).2.1 fun ω u =>
    let ⟨ω', p, q⟩ := aux_sym_5928 ω u; let ⟨τ, r, g, t, u⟩ := (h ω' p).2.2
    ⟨τ, r, g, t, u.1, fun ν i => (u.2 ν i).trans (by rw [q ν i.1])⟩
end aux_sym_6671.aux_sym_3065.aux_sym_2249
