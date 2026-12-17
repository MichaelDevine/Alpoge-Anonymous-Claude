import Proofs.Matrix.MatrixRingHomAlgHomDefs
import Proofs.NumberField.NumberFieldMvpolyMatrix121
import Proofs.IntermediateField.IntermediateFieldValuationDerivation69

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2206.aux_sym_5471
open aux_sym_6671.AuxNs6498 aux_sym_1752 Subring
open aux_sym_4702 (aux_sym_6157 AuxNs895 Is)
open aux_sym_4702.aux_sym_6157 (aux_injective_lem_259 aux_eq_lem_9955 aux_eq_lem_303 aux_eq_lem_12397 aux_eq_lem_28 aux_lem_10103 aux_lem_17953 aux_lem_8148 alg_hom_lem_50 coeff_lem_24 aux_eq_lem_15515 eval_eq_lem_118 aux_lem_25856 aux_eq_lem_11073 aux_sym_4831)
open aux_sym_7961 (Val)
open aux_sym_7922 (AuxNs5727)
variable {D : AuxStruct54} {C : D.AuxNs171} {s : AuxNs38} {K : aux_sym_6424} {T : aux_sym_6157} {o : AuxNs895 T D} {m : T.aux_sym_6412} {ε : m.κ ≃ Fin (C.r 3)} {W : aux_sym_1752 D C s K}
  {ψ : W.F ≃+* T.F} {f f' z : T.R} {j j' M : ℕ} {g : T.G} {x : T.X} {a b : W.F} {i : Fin (C.r 3)} {e : T.R →+* W.F}
  {V : ValuationSubring ℂ} {A : Subgroup T.G} {y : aux_sym_3583 D.n ℝ}

theorem aux_lem_14571 (h : T.aux_sym_235 j f) (h' : T.aux_sym_235 j f') : T.aux_sym_235 j (f + f') := fun s x => by simp only [map_add, h s x, h' s x, mul_add]
theorem aux_lem_22058 : T.aux_sym_235 0 1 := fun s x => by simp
theorem aux_lem_12914 : T.aux_sym_235 j 0 := fun s x => by simp
theorem aux_lem_20373 (h : T.aux_sym_235 1 z) (n : ℕ) : T.aux_sym_235 n (z ^ n) := by have := aux_lem_17953 h n; rwa [one_mul] at this
theorem aux_lem_14219 (n : f' ≠ 0) (h' : T.aux_sym_235 j' f') (h : T.aux_sym_235 (j + j') (f * f')) : T.aux_sym_235 j f := by
  have e : T.aux_sym_9676 f = Polynomial.monomial j f := mul_right_cancel₀ (b := Polynomial.monomial j' f') (by simpa using n) (by
    rw [Polynomial.monomial_mul_monomial, ← aux_eq_lem_15515 h, map_mul, aux_eq_lem_15515 h'])
  have := coeff_lem_24 f j
  rwa [e, Polynomial.coeff_monomial_same] at this
theorem aux_ne_zero_lem_883 (n : f ≠ 0) : T.ι f ≠ 0 := (map_ne_zero_iff _ aux_injective_lem_259).2 n
theorem aux_ne_zero_lem_830 (n : T.ev x f ≠ 0) : f ≠ 0 := fun e => n (by rw [e, map_zero])
theorem aux_mem_lem_2268 (f : T.R) : f ∈ T.aux_sym_35 ⊥ := fun g m => by rw [Subgroup.mem_bot.1 m, map_one]; rfl
theorem aux_sym_4111 (a : T.F) : ∃ j p q, T.aux_sym_235 j p ∧ T.aux_sym_235 j q ∧ q ≠ 0 ∧ T.φ a * T.ι q = T.ι p := by
  obtain ⟨j, p, q, u, v, w⟩ := (T.aux_sym_1453 _).1 ⟨a, rfl⟩
  by_cases c : q = 0
  · exact ⟨0, 0, 1, aux_lem_12914, aux_lem_22058, one_ne_zero, by simp [w, c]⟩
  · exact ⟨j, p, q, u, v, c, by rw [w, div_mul_cancel₀ _ (aux_ne_zero_lem_883 c)]⟩
theorem aux_sym_5556 {S : Subring T.R} (co : ∀ f ∈ S, ∀ j, (T.aux_sym_9676 f).coeff j ∈ S) (z : S) (aux_sym_7014 : T.aux_sym_235 1 z.1) (b : S) :
    ∃ (N : ℕ) (b' : S), T.aux_sym_235 N b'.1 ∧ ∀ (X : Type) [CommRing X] (v : S →+* X), v z = 1 → v b' = v b := by
  have e : ∑ j ∈ Finset.range ((T.aux_sym_9676 b.1).natDegree + 1), (⟨_, co _ b.2 j⟩ : S) = b := Subtype.ext (by
    simpa [Polynomial.eval_eq_sum_range] using eval_eq_lem_118 b.1)
  refine ⟨(T.aux_sym_9676 b.1).natDegree, ∑ j ∈ Finset.range ((T.aux_sym_9676 b.1).natDegree + 1), ⟨_, co _ b.2 j⟩ * z ^ ((T.aux_sym_9676 b.1).natDegree - j),
    Finset.sum_induction _ (fun c : S => T.aux_sym_235 _ c.1) (fun _ _ => aux_lem_14571) aux_lem_12914 fun j k => ?_, fun X _ v u => .trans ?_ (congrArg v e)⟩
  · have := aux_lem_10103 (coeff_lem_24 b.1 j) (aux_lem_20373 aux_sym_7014 ((T.aux_sym_9676 b.1).natDegree - j))
    rwa [Nat.add_sub_cancel' (Finset.mem_range_succ_iff.1 k)] at this
  · simp only [map_sum, map_mul, map_pow, u, one_pow, mul_one]
theorem aux_eq_lem_6071 {d : ℕ} {α : aux_sym_5046 D.n ℚ} (o : AuxNs895 T D) (h : aux_sym_10430 D D d α) : ∃ g, o.mat g = α := (o.inj.2 α).2 ⟨d, h⟩
theorem aux_iff_lem_1186 (L : AuxNs5727 (D' := D) o 1 M A) : g ∈ A ↔ ∃ γ ∈ D.aux_sym_5807 M, o.mat g = aux_sym_3395 γ.1 := by
  simpa only [Matrix.one_mul, Matrix.mul_one] using L g
theorem aux_lem_27154 (L : AuxNs5727 (D' := D) o 1 M A) {γ : aux_sym_5527 D.n} (h : γ ∈ D.aux_sym_5807 M) : ∃ g ∈ A, o.mat g = aux_sym_3395 γ.1 :=
  let ⟨g, u⟩ := aux_eq_lem_6071 o (aux_lem_11085 h); ⟨g, (aux_iff_lem_1186 L).2 ⟨γ, h, u⟩, u⟩
theorem aux_iff_lem_1609 (L : AuxNs5727 (D' := D) o 1 M A) : a ∈ W.AuxNs34 M ↔ ∀ g ∈ A, W.π (o.mat g) a = a := aux_iff_lem_75.trans
  ⟨fun h _ k => let ⟨γ, u, v⟩ := (aux_iff_lem_1186 L).1 k; v ▸ h γ u, fun h _ k => let ⟨g, u, v⟩ := aux_lem_27154 L k; v ▸ h g u⟩
theorem aux_le_lem_10405 (h : Is o 1 C 3 m) (v : AuxNs1460 M) (L : AuxNs5727 (D' := D) o 1 M A) : A ≤ m.Γ := fun _ k =>
  let ⟨γ, u, w⟩ := (aux_iff_lem_1186 L).1 k; (aux_iff_lem_1186 h.aux_sym_5807).2 ⟨γ, aux_sym_10111 v.2 u, w⟩
theorem aux_lem_26991 (h : Is o 1 C 3 m) (v : AuxNs1460 M) (L : AuxNs5727 (D' := D) o 1 M A) : m.AuxNs34 A :=
  ⟨(o.op A).2 ⟨M, v.1, fun _ γ u w => (aux_iff_lem_1186 L).2 ⟨γ, u, w⟩⟩, aux_le_lem_10405 h v L, ⟨fun g k c => by
    obtain ⟨γ, u, w⟩ := (aux_iff_lem_1186 L).1 k
    obtain ⟨δ, u', w'⟩ := (aux_iff_lem_1186 h.aux_sym_5807).1 c.2
    obtain ⟨γ', p, q⟩ := aux_eq_lem_3146 (M := M) (aux_lem_11085 u') (δ := γ) (by simpa using u)
    refine (aux_iff_lem_1186 (g := c.1 * g.1 * c.1⁻¹) L).2 ⟨γ', p, ?_⟩
    rw [← w, ← w'] at q
    rw [map_mul, map_mul]
    exact (congrArg (· * o.mat c.1⁻¹) q).trans (by rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one])⟩⟩
theorem aux_exists_lem_479 (o : AuxNs895 T D) (M : ℕ) : ∃ A, AuxNs5727 (D' := D) o 1 M A :=
  ⟨⟨⟨⟨{g | ∃ γ ∈ D.aux_sym_5807 M, o.mat g = aux_sym_3395 γ.1}, fun ⟨γ, u, w⟩ ⟨δ, u', w'⟩ => ⟨γ * δ, mul_mem u u', by rw [map_mul, w, w', aux_lem_23664]⟩⟩,
    1, one_mem _, (map_one _).trans aux_sym_1308.symm⟩, fun ⟨γ, u, w⟩ => ⟨γ⁻¹, inv_mem u, by
      rw [← aux_lem_692, ← w]; exact (Matrix.inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel, map_one])).symm⟩⟩,
    fun g => by simp only [Matrix.one_mul, Matrix.mul_one]; rfl⟩
theorem inj (ψ : W.F ≃+* T.F) (h : T.φ (ψ a) = T.φ (ψ b)) : a = b := ψ.injective (T.φ.injective h)
def aux_sym_1348 (ψ : W.F ≃+* T.F) (z : T.R) (e : T.R →+* W.F) : Prop := z ≠ 0 ∧ ∀ j f, T.aux_sym_235 j f → T.φ (ψ (e f)) = T.ι f / T.ι z ^ j
theorem aux_sym_1348.iff (h : aux_sym_1348 ψ z e) (d : T.aux_sym_235 j f) : T.φ (ψ a) * T.ι z ^ j = T.ι f ↔ e f = a := by
  rw [← eq_div_iff (pow_ne_zero _ (aux_ne_zero_lem_883 h.1)), ← h.2 j f d]
  exact ⟨fun u => (inj ψ u).symm, fun u => u ▸ rfl⟩
theorem aux_sym_1348.aux_sym_62 (h : aux_sym_1348 ψ z e) (d : T.aux_sym_235 1 z) : e z = 1 := (h.iff d).1 (by simp)

variable (t : aux_sym_5232 o m ε W ψ)
include t
theorem aux_sym_5578 (g g' : T.G) (l i) : T.φ (ψ (W.ζ (o.mat g) l / W.ζ (o.mat g') i)) =
    T.ι (T.ρ g⁻¹ (m.z (ε.symm l))) / T.ι (T.ρ g'⁻¹ (m.z (ε.symm i))) := by
  rw [map_div₀, map_div₀, ← t.aux_sym_10622, ← t.aux_sym_10622, mul_div_mul_right _ _ (aux_ne_zero_lem_883 T.aux_sym_5277.1)]
theorem aux_sym_7014 (g : T.G) (l i) : T.φ (ψ (W.ζ (o.mat g) l / W.ζ 1 i)) = T.ι (T.ρ g⁻¹ (m.z (ε.symm l))) / T.ι (m.z (ε.symm i)) := by
  have := aux_sym_5578 t g 1 l i
  rwa [map_one o.mat, inv_one, map_one T.ρ] at this
theorem aux_sym_5926 (i l) : T.φ (ψ (W.f i l)) = T.ι (m.z (ε.symm l)) / T.ι (m.z (ε.symm i)) := by
  have := aux_sym_7014 t 1 l i
  rwa [map_one o.mat, inv_one, map_one T.ρ] at this
theorem aux_lem_10239 : W.ζ 1 i ≠ 0 ↔ m.z (ε.symm i) ≠ 0 := by
  have := t.aux_sym_10622 1 i
  rw [map_one o.mat, inv_one, map_one T.ρ, AlgEquiv.one_apply] at this
  rw [← map_ne_zero_iff _ aux_injective_lem_259 (x := m.z _), ← this]
  simp [T.aux_sym_5277.1]
theorem aux_decl_401 (n : W.ζ 1 i ≠ 0) : ∃ e, aux_sym_1348 ψ (m.z (ε.symm i)) e :=
  let ⟨e, h⟩ := aux_sym_4702.aux_sym_6157.aux_decl_401 (m.aux_sym_7014 _) ((aux_lem_10239 t).1 n)
  ⟨ψ.symm.toRingHom.comp e, h.1, fun j f d => (congrArg T.φ (ψ.apply_symm_apply _)).trans (h.2 j f d)⟩
theorem aux_eq_lem_4024 (u : T.φ (ψ a) * T.ι f' = T.ι f) (g : T.G) : T.φ (ψ (W.π (o.mat g) a)) * T.ι (T.ρ g⁻¹ f') = T.ι (T.ρ g⁻¹ f) := by
  have := congrArg (T.ext (T.ρ g⁻¹).toRingEquiv) u
  rwa [map_mul, aux_eq_lem_9955, aux_eq_lem_9955, ← t.pi] at this
variable (h : aux_sym_1348 ψ (m.z (ε.symm i)) e)
include h
theorem alg_hom_eq_lem_108 (c : aux_sym_4014) : e (algebraMap _ _ c) = algebraMap _ _ c := (h.iff (alg_hom_lem_50 c)).1 (by rw [t.cs, pow_zero, mul_one])
theorem aux_eq_lem_6905 (l) : e (m.z (ε.symm l)) = W.f i l := inj ψ (by rw [h.2 1 _ (m.aux_sym_7014 _), aux_sym_5926 t, pow_one])
theorem aux_mem_lem_470 : ∀ f ∈ m.A V ⊤, e f ∈ W.Z V.toSubring i := m.aux_sym_4136 (S := (W.Z V.toSubring i).comap e)
  (fun c u => show e _ ∈ _ from (alg_hom_eq_lem_108 t h c).symm ▸ le_sup_left (a := aux_sym_2745 _ _) (aux_sym_3826 u))
  fun k => show e (m.z k) ∈ W.Z _ i by rw [← ε.symm_apply_apply k, aux_eq_lem_6905 t h]; exact aux_mem_lem_1974 _
theorem aux_lem_22489 (u : IsIntegral (m.A V ⊤) f) : e f ∈ W.aux_sym_5530 (W.Z V.toSubring i) := u.map_of_comp_eq (e.restrict _ _ (aux_mem_lem_470 t h)) e rfl
theorem aux_eq_lem_4852 (k : g ∈ m.Γ) (f : T.R) : W.π (o.mat g) (e f) = e (T.ρ g⁻¹ f) := by
  obtain ⟨N, c, u, rfl⟩ := T.aux_sym_8744 f
  simp only [map_sum]
  refine Finset.sum_congr rfl fun j _ => ((h.iff (aux_lem_8148 (u j))).1 ?_).symm
  have := aux_eq_lem_4024 t ((congrArg _ (map_pow T.ι _ j)).trans ((h.iff (u j)).2 rfl)) g
  rwa [map_pow, m.aux_sym_961 _ _ (inv_mem k), map_pow] at this
theorem aux_mem_lem_1191 (v : AuxNs1460 M) (L : AuxNs5727 (D' := D) o 1 M A) : ∀ f ∈ m.B V A, e f ∈ W.B V.toSubring M i := fun f u =>
  ⟨(aux_iff_lem_1609 L).2 fun g k => by rw [aux_eq_lem_4852 t h (aux_le_lem_10405 t.is.1 v L k), (m.aux_sym_7997.1 u).1 _ (inv_mem k)], aux_lem_22489 t h (m.aux_sym_7997.1 u).2⟩
theorem aux_eq_lem_12474 (u : a ∈ W.Z V.toSubring i) : ∃ j, ∃ f ∈ m.A V ⊤, T.aux_sym_235 j f ∧ e f = a := by
  obtain ⟨f, k, rfl⟩ := aux_sym_3820 (S := (m.A V ⊤).map e) (aux_le_lem_7038 fun c v => ⟨_, m.aux_sym_3826 v, alg_hom_eq_lem_108 t h c⟩) (fun l => ⟨_, m.aux_mem_lem_1810 V _, aux_eq_lem_6905 t h l⟩) u
  obtain ⟨N, b, p, q⟩ := aux_sym_5556 (fun _ => m.coeff_mem_lem_2) ⟨_, m.aux_mem_lem_1810 V (ε.symm i)⟩ (m.aux_sym_7014 _) ⟨f, k⟩
  exact ⟨N, b, b.2, p, q _ (e.comp (Subring.subtype _)) (h.aux_sym_62 (m.aux_sym_7014 _))⟩
theorem aux_eq_lem_14387 (u : a ∈ W.aux_sym_5530 (W.Z V.toSubring i)) : ∃ j f, IsIntegral (m.A V ⊤) f ∧ T.aux_sym_235 j f ∧ e f = a := by
  obtain ⟨n, v⟩ := aux_exists_lem_567 (S := (m.A V ⊤).map T.ι) ⟨_, m.aux_mem_lem_1810 V (ε.symm i), rfl⟩ (of_ring_hom_subring_lem (T.φ.comp ψ.toRingHom) (fun s k => aux_lem_19358 (by
    obtain ⟨j, f, p, q, r⟩ := aux_eq_lem_12474 t h k
    exact ⟨j, f, p, ((mul_comm _ _).trans ((h.iff q).2 r)).symm⟩)) u)
  have v' : IsIntegral (m.A V ⊤) (T.ι (m.z (ε.symm i)) ^ n * T.φ (ψ a)) :=
    v.map_of_comp_eq ((m.A V ⊤).equivMapOfInjective T.ι aux_injective_lem_259).symm.toRingHom (.id _) (RingHom.ext fun b =>
      congrArg Subtype.val (((m.A V ⊤).equivMapOfInjective T.ι aux_injective_lem_259).apply_symm_apply b))
  obtain ⟨f, r⟩ := IsIntegrallyClosed.isIntegral_iff.1 (v'.tower_top (A := T.R))
  obtain ⟨j, p, q, dp, dq, q0, w⟩ := aux_sym_4111 (ψ a)
  have d : T.aux_sym_235 n f := aux_lem_14219 q0 dq (by
    rw [show f * q = m.z (ε.symm i) ^ n * p from aux_injective_lem_259 (by rw [map_mul, map_mul, r, mul_assoc, w, map_pow])]
    exact aux_lem_10103 (aux_lem_20373 (m.aux_sym_7014 _) n) dp)
  exact ⟨n, f, isIntegral_algebraMap_iff.1 (r.symm ▸ v'), d, (h.iff d).1 ((mul_comm _ _).trans r.symm)⟩
theorem aux_eq_lem_3843 (v : AuxNs1460 M) (L : AuxNs5727 (D' := D) o 1 M A) (u : a ∈ W.B V.toSubring M i) : ∃ j, ∃ f ∈ m.B V A, T.aux_sym_235 j f ∧ e f = a := by
  obtain ⟨j, f, p, q, rfl⟩ := aux_eq_lem_14387 t h u.2
  refine ⟨j, f, m.aux_sym_7997.2 ⟨fun g k => aux_injective_lem_259 (((h.iff (aux_lem_8148 q)).2 ?_).symm.trans ((h.iff q).2 rfl)), p⟩, q, rfl⟩
  rw [← (aux_iff_lem_1609 L).1 u.1 _ (inv_mem k), aux_eq_lem_4852 t h (aux_le_lem_10405 t.is.1 v L (inv_mem k)), inv_inv]
omit t h
theorem aux_sym_3798 : auxDef_4049 := fun _ _ _ _ _ _ m _ _ _ _ _ _ t _ _ n _ =>
  let ⟨_, h⟩ := aux_decl_401 t n
  ⟨⟨fun u => let ⟨j, f, p, q, r⟩ := aux_eq_lem_12474 t h u; ⟨j, f, p, q, (h.iff q).2 r⟩, fun ⟨_, f, p, q, r⟩ => (h.iff q).1 r ▸ aux_mem_lem_470 t h f p⟩,
    ⟨fun u => let ⟨j, f, p, q, r⟩ := aux_eq_lem_14387 t h u; ⟨j, f, m.aux_sym_7997.2 ⟨aux_mem_lem_2268 f, p⟩, q, (h.iff q).2 r⟩,
      fun ⟨_, _, p, q, r⟩ => (h.iff q).1 r ▸ aux_lem_22489 t h (m.aux_sym_7997.1 p).2⟩, fun _ _ v L =>
    ⟨fun u => let ⟨j, f, p, q, r⟩ := aux_eq_lem_3843 t h v L u; ⟨j, f, p, q, (h.iff q).2 r⟩, fun ⟨_, f, p, q, r⟩ => (h.iff q).1 r ▸ aux_mem_lem_1191 t h v L f p⟩⟩

end aux_sym_6671.aux_sym_2206.aux_sym_5471
