module

public import Proofs.Measure.MeasureZmodPrime8
public import Proofs.Finset.NnrealFinsetCardEq2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355

section AuxNs985
variable {τ Γ Δ Θ : Type} [Fintype τ] [DecidableEq τ] [Fintype Γ] {e : τ → aux_sym_1797 → Γ}

omit [Fintype τ] [DecidableEq τ] in
theorem AuxNs2909.surjective {Z : aux_sym_1797 → Γ} (h : AuxNs2909 Z) : Function.Surjective Z := fun c => by
  by_contra hc
  have : Nonempty Γ := ⟨c⟩
  have e := h.2 c
  rw [aux_sym_297, Set.eq_empty_of_forall_notMem (s := {ω | Z ω = c}) fun ω hω => hc ⟨ω, hω⟩, measureReal_empty] at e
  exact (one_div_pos.2 (Nat.cast_pos.2 Fintype.card_pos)).ne e

omit [Fintype τ] [DecidableEq τ] in
theorem AuxNs2909.aux_lem_15845 {Z Z' : aux_sym_1797 → Γ} (h : AuxNs2909 Z) (e : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') : AuxNs2909 Z' := by
  obtain ⟨r, hr⟩ := h.surjective.hasRightInverse
  have inj : Function.Injective (Z' ∘ r) := fun a b hab => by rw [← hr a, ← hr b]; exact (e _ _).2 hab
  have : Z' = Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj) ∘ Z :=
    funext fun ω => (e _ _).1 (hr (Z ω)).symm
  rw [this]
  exact h.comp (aux_lem_18682 _)

theorem aux_lem_9246 (he : AuxNs2909 fun ω a => e a ω) (P : τ → Prop) [DecidablePred P] :
    AuxNs2909 (aux_sym_352 (fun ω (a : {a // P a}) => e a ω) fun ω (a : {a // ¬P a}) => e a ω) :=
  he.comp (aux_lem_18682 (Equiv.piEquivPiSubtypeProd P fun _ => Γ))

theorem aux_lem_4968 (he : AuxNs2909 fun ω a => e a ω) (P : τ → Prop) {Z : aux_sym_1797 → Δ} {Z' : aux_sym_1797 → Θ}
    (aux_sym_5944 : ∀ ω ω', (∀ a, P a → e a ω = e a ω') → Z ω = Z ω')
    (hZ' : ∀ ω ω', (∀ a, ¬P a → e a ω = e a ω') → Z' ω = Z' ω') : Indep Z Z' := by
  classical
  exact (aux_sym_3104.1 (aux_lem_9246 he P)).2.2.mono (fun ω ω' h => aux_sym_5944 ω ω' fun a ha => congrFun h ⟨a, ha⟩)
    fun ω ω' h => hZ' ω ω' fun a ha => congrFun h ⟨a, ha⟩

omit [Fintype τ] [DecidableEq τ] in
theorem aux_lem_21941 {E₁ E₂ : aux_sym_1797 → Γ} : (AuxNs2909 fun ω α => ![E₁, E₂] α ω) ↔ AuxNs2909 (aux_sym_352 E₁ E₂) := by
  refine ⟨fun h => h.comp (aux_lem_18682 (finTwoArrowEquiv Γ)), fun h => ?_⟩
  convert h.comp (aux_lem_18682 (finTwoArrowEquiv Γ).symm) using 1
  funext ω α
  fin_cases α <;> rfl

variable {K : Type} [Field K] {W : AuxStruct53 K} [W.IsDense]
theorem eq_of_finset_lem_384 (he : AuxNs2909 fun ω a => e a ω) (s : Finset τ) {Z : aux_sym_1797 → Δ}
    (aux_sym_5944 : ∀ ω ω', Z ω = Z ω' ↔ ∀ a ∈ s, e a ω = e a ω') : aux_sym_9505 W Z = aux_sym_4518 s fun a => aux_sym_9505 W (e a) := by
  obtain ⟨aux_sym_4795, ind⟩ := aux_iff_lem_1763.1 he
  obtain ⟨𝒦, flat, mem, -⟩ := aux_mem_lem_1470 (W := W) ind fun a => ⟨aux_lem_13361 (aux_sym_4795 a).1, aux_sym_9660 (aux_sym_4795 a).1⟩
  have key : aux_sym_9505 W (fun ω (a : s) => e a ω) = aux_sym_4518 s fun a => aux_sym_9505 W (e a) := by
    clear aux_sym_5944
    induction s using Finset.induction_on with
    | empty =>
      rw [aux_sym_8059, ← aux_eq_zero_lem_579 (W := W) ()]
      exact aux_eq_lem_12077 (fun _ _ _ => Subsingleton.elim _ _) fun _ _ _ => rfl
    | insert a s ha ih =>
      rw [eq_of_finset_lem_289 flat ha fun b _ => mem b, ← ih, ← (aux_sym_9780 (aux_lem_4968 he (· = a) (fun _ _ h => h a rfl)
        fun _ _ h => funext fun b : s => h b fun hb => ha (hb ▸ b.2))).1]
      refine aux_eq_lem_12077 (fun ω ω' h => funext fun b => ?_) fun ω ω' h => Prod.ext
        (congrFun h ⟨a, Finset.mem_insert_self a s⟩) (funext fun b => congrFun h ⟨b, Finset.mem_insert_of_mem b.2⟩)
      rcases Finset.mem_insert.1 b.2 with hb | hb
      · rw [hb]; exact congrArg Prod.fst h
      · exact congrFun (congrArg Prod.snd h) ⟨b, hb⟩
  rw [← key]
  exact aux_eq_lem_12077 (fun ω ω' h => (aux_sym_5944 ω ω').2 fun a ha => congrFun h ⟨a, ha⟩)
    fun ω ω' h => funext fun a => (aux_sym_5944 ω ω').1 h a a.2

omit [Fintype τ] [DecidableEq τ] [Fintype Γ] in
theorem aux_eq_zero_lem_205 {Z : aux_sym_1797 → Δ} {Z' : aux_sym_1797 → Θ} (h : Indep Z Z') {y : W.M.F} (hy : aux_sym_34 Z y) :
    aux_sym_6129 y (aux_sym_9505 W (aux_sym_352 Z Z')) = aux_sym_6129 y (aux_sym_9505 W Z) ∧ aux_sym_6129 y (aux_sym_9505 W Z') = 0 := by
  have zero : AuxNs3846 (0 : W.M.F) := fun u _ => (aux_eq_zero_lem_1076 u).le
  have prod := (dist_eq_lem_155 h.symm (aux_lem_13361 h.2.1) zero (by simpa using aux_lem_13361 h.2.1) (aux_sym_9660 h.2.1)
    (aux_lem_5172 Z').1.zero (aux_sym_9660 h.1) hy).2.1
  refine ⟨?_, by rw [aux_sym_876, aux_eq_zero_lem_338 h.symm (aux_lem_13361 h.2.1) (aux_sym_9660 h.2.1) hy]⟩
  rw [(aux_sym_9780 h).1, aux_sym_7494, aux_sym_876, aux_sym_876 y]
  simpa using prod
end AuxNs985

section Frames
variable {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] {n : ℕ}

theorem iff_of_zmod_lem_8 {i : ℕ} (hi : i ≤ n) (x y : ZMod (p ^ n)) :
    aux_sym_27 p i x = aux_sym_27 p i y ↔ ∀ k < i, aux_sym_1611 p k x = aux_sym_1611 p k y := by
  refine ⟨fun h k hk => by rw [← eq_of_zmod_lem_174 hk hi, h, eq_of_zmod_lem_174 hk hi], fun h => (zmod_bijective_lem_5 i).1 ?_⟩
  funext k
  simp only [eq_of_zmod_lem_174 k.2 hi, h k k.2]

def zmodDef_46 (a : σ → ZMod (p ^ n)) (E : σ → aux_sym_1797 → ZMod (p ^ n)) : aux_sym_1797 → ZMod (p ^ n) := fun ω =>
  (Equiv.ofBijective _ (zmod_bijective_lem_5 n)).symm fun i : Fin n => aux_sym_623 i a E ω
theorem eq_of_zmod_lem_117 (a : σ → ZMod (p ^ n)) (E : σ → aux_sym_1797 → ZMod (p ^ n)) {i : ℕ} (hi : i < n) :
    aux_sym_1611 p i ∘ zmodDef_46 a E = aux_sym_623 i a E := funext fun ω =>
  congrFun ((Equiv.ofBijective _ (zmod_bijective_lem_5 n)).apply_symm_apply fun i : Fin n => aux_sym_623 i a E ω) ⟨i, hi⟩

def AuxNs6494 (E L : σ → aux_sym_1797 → ZMod (p ^ n)) : Prop := ∀ i ≤ n, ∀ ω ω',
  (∀ α, aux_sym_27 p i (E α ω) = aux_sym_27 p i (E α ω')) ↔ ∀ α, aux_sym_27 p i (L α ω) = aux_sym_27 p i (L α ω')

variable [DecidableEq σ] {E L : σ → aux_sym_1797 → ZMod (p ^ n)}
omit [Fintype σ] [DecidableEq σ] in
theorem AuxNs6494.aux_decl_255 (h : AuxNs6494 E L) (ω ω' : aux_sym_1797) :
    (fun α => E α ω) = (fun α => E α ω') ↔ (fun α => L α ω) = fun α => L α ω' := by
  simpa only [eq_of_zmod_lem_193, funext_iff] using h n le_rfl ω ω'
theorem AuxNs6494.aux_sym_4795 (h : AuxNs6494 E L) (hE : AuxNs2909 fun ω α => E α ω) : AuxNs2909 fun ω α => L α ω := hE.aux_lem_15845 h.aux_decl_255

private theorem sum_iff_of_matrix_ring_hom_lem {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {g : Matrix σ σ R} (hg : IsUnit g)
    (x y : σ → S) : (∀ α, x α = y α) ↔ ∀ α, ∑ β, φ (g α β) * x β = ∑ β, φ (g α β) * y β :=
  ⟨fun h α => by simp only [h], fun h => congrFun
    (Matrix.mulVec_injective_of_isUnit (hg.map φ.mapMatrix) (funext h))⟩

theorem of_matrix_zmod_lem_5 (E : σ → aux_sym_1797 → ZMod (p ^ n)) {g : Matrix σ σ (ZMod (p ^ n))} (hg : IsUnit g) :
    AuxNs6494 E fun α => aux_sym_378 (g α) E := fun i hi ω ω' => by
  simpa only [zmod_eq_lem_170 hi, aux_sym_378, map_sum, map_mul] using sum_iff_of_matrix_ring_hom_lem (ZMod.castHom (pow_dvd_pow p hi) _) hg _ _

theorem zmod_eq_lem_209 (x : ZMod (p ^ (n + 1))) :
    aux_sym_1611 p 0 x = ZMod.castHom (dvd_pow_self p n.succ_ne_zero) (ZMod p) x := by
  simp [aux_sym_1611]

theorem of_matrix_zmod_lem_7 (E : σ → aux_sym_1797 → ZMod (p ^ (n + 1))) {g : Matrix σ σ (ZMod (p ^ (n + 1)))} (hg : IsUnit g) :
    AuxNs6494 E fun α => zmodDef_46 (g α) E := fun i hi ω ω' => by
  simp only [iff_of_zmod_lem_8 hi]
  rw [forall_comm, forall_comm (α := σ)]
  refine forall_congr' fun k => ?_
  rw [forall_comm, forall_comm (α := σ)]
  refine forall_congr' fun hk => ?_
  have dg := fun α ω => congrFun (eq_of_zmod_lem_117 (g α) E (hk.trans_le hi)) ω
  simp only [Function.comp_apply] at dg
  simpa only [dg, aux_sym_623, aux_sym_378, zmod_eq_lem_209, Function.comp_apply] using sum_iff_of_matrix_ring_hom_lem _ hg _ _

theorem aux_sym_8692 (hE : AuxNs2909 fun ω α => E α ω) :
    AuxNs2909 fun ω (a : σ × Fin n) => (aux_sym_1611 p a.2 ∘ E a.1) ω :=
  hE.comp (aux_lem_18682 ((Equiv.arrowCongr (Equiv.refl σ) (Equiv.ofBijective _ (zmod_bijective_lem_5 n))).trans
    (Equiv.curry σ (Fin n) (ZMod p)).symm))
end Frames

end aux_sym_4249.aux_sym_1256
