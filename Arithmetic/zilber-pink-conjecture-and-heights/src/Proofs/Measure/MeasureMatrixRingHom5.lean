module

public import Proofs.Measure.MeasureZmodPrime162

public import Proofs.Finset.NnrealFinsetCardEq5

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Indep
export _root_.aux_sym_4249.aux_sym_1256.Indep (mono symm)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Indep
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (aux_mem_lem_1470 zmod_bijective_lem_5 aux_eq_zero_lem_1626 eq_of_finset_lem_289 zmod_eq_lem_170 aux_iff_lem_1763)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256

open aux_sym_10020 AuxNs355

section AuxNs985

variable {τ Γ Δ Θ : Type} [Fintype τ] [DecidableEq τ] [Fintype Γ] {e : τ → aux_sym_1797 → Γ}

omit [Fintype τ] [DecidableEq τ] in
theorem AuxNs2909.surjective {Z : aux_sym_1797 → Γ} (h : AuxNs2909 Z) : Function.Surjective Z := fun c => by
  by_contra hc
  have h0 := h.2 c
  simp [aux_sym_297, not_exists.1 hc] at h0
  exact Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨c⟩).ne' h0.symm

omit [Fintype τ] [DecidableEq τ] in
theorem AuxNs2909.aux_lem_15845 {Z Z' : aux_sym_1797 → Γ} (h : AuxNs2909 Z) (e : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') :
    AuxNs2909 Z' := by
  have hs := h.surjective
  let f : Γ → Γ := fun c => Z' (hs c).choose
  have hf : ∀ ω, f (Z ω) = Z' ω := fun ω => (e _ _).1 (hs (Z ω)).choose_spec
  have hinj : Function.Injective f := fun a b hab => by
    simpa only [(hs a).choose_spec, (hs b).choose_spec] using (e _ _).2 hab
  simpa [hf] using aux_sym_1069.aux_lem_17925 h (Equiv.ofBijective f hinj.bijective_of_finite)

theorem aux_lem_9246 (he : AuxNs2909 fun ω a => e a ω) (P : τ → Prop) [DecidablePred P] :
    AuxNs2909 (aux_sym_352 (fun ω (a : {a // P a}) => e a ω) fun ω (a : {a // ¬P a}) => e a ω) :=
  aux_sym_1069.aux_lem_17925 he (Equiv.piEquivPiSubtypeProd P fun _ => Γ)

theorem aux_lem_4968 (he : AuxNs2909 fun ω a => e a ω) (P : τ → Prop) {Z : aux_sym_1797 → Δ} {Z' : aux_sym_1797 → Θ}
    (aux_sym_5944 : ∀ ω ω', (∀ a, P a → e a ω = e a ω') → Z ω = Z ω')
    (hZ' : ∀ ω ω', (∀ a, ¬P a → e a ω = e a ω') → Z' ω = Z' ω') : Indep Z Z' := by
  classical
  exact Indep.mono (aux_sym_3104.1 (aux_lem_9246 he P)).2.2
    (fun ω ω' hw => aux_sym_5944 ω ω' fun a ha => congrFun hw ⟨a, ha⟩)
    fun ω ω' hw => hZ' ω ω' fun a ha => congrFun hw ⟨a, ha⟩

omit [Fintype τ] [DecidableEq τ] in
theorem aux_lem_21941 {E₁ E₂ : aux_sym_1797 → Γ} : (AuxNs2909 fun ω α => ![E₁, E₂] α ω) ↔ AuxNs2909 (aux_sym_352 E₁ E₂) := by
  refine ⟨fun h => aux_sym_1069.aux_lem_17925 h (finTwoArrowEquiv Γ), fun h => ?_⟩
  convert aux_sym_1069.aux_lem_17925 h (finTwoArrowEquiv Γ).symm using 2 with ω
  simp [funext_iff, Fin.forall_fin_two]

variable {K : Type} [Field K] {W : AuxStruct53 K} [W.IsDense]

theorem eq_of_finset_lem_384 (he : AuxNs2909 fun ω a => e a ω) (s : Finset τ) {Z : aux_sym_1797 → Δ}
    (aux_sym_5944 : ∀ ω ω', Z ω = Z ω' ↔ ∀ a ∈ s, e a ω = e a ω') :
    aux_sym_9505 W Z = aux_sym_4518 s fun a => aux_sym_9505 W (e a) := by
  classical
  obtain ⟨𝒦, hK, hx, -⟩ := aux_mem_lem_1470 (aux_iff_lem_1763.1 he).2 (x := fun a => aux_sym_9505 W (e a))
    fun a => ⟨aux_lem_13361 ((aux_iff_lem_1763.1 he).1 a).1, aux_sym_9660 ((aux_iff_lem_1763.1 he).1 a).1⟩
  induction s using Finset.induction_on generalizing Δ with
  | empty =>
    rw [aux_eq_zero_lem_1626 (by simp), aux_eq_lem_12077 (Z' := fun _ : aux_sym_1797 => ())
      (fun ω ω' _ => (aux_sym_5944 ω ω').2 (by simp)) (fun _ _ _ => rfl), aux_eq_zero_lem_579]
  | insert a s ha ih =>
    rw [eq_of_finset_lem_289 hK ha fun i _ => hx i, ← ih (Z := fun ω (b : s) => e b ω)
      (fun ω ω' => by simp [funext_iff]), ← (aux_sym_9780 (aux_lem_4968 he (· = a) (Z := e a)
      (Z' := fun ω (b : s) => e b ω) (fun ω ω' h => h a rfl)
      fun ω ω' h => funext fun b => h b (by rintro rfl; exact ha b.2))).1]
    exact aux_eq_lem_12077 (fun ω ω' h => by simp_all [funext_iff]) fun ω ω' h => by simp_all

omit [Fintype τ] [DecidableEq τ] [Fintype Γ] in
theorem aux_eq_zero_lem_205 {Z : aux_sym_1797 → Δ} {Z' : aux_sym_1797 → Θ} (h : Indep Z Z') {y : W.M.F} (hy : aux_sym_34 Z y) :
    aux_sym_6129 y (aux_sym_9505 W (aux_sym_352 Z Z')) = aux_sym_6129 y (aux_sym_9505 W Z) ∧ aux_sym_6129 y (aux_sym_9505 W Z') = 0 := by
  refine ⟨?_, by rw [aux_sym_876]; exact aux_eq_zero_lem_338 (Indep.symm h) (aux_lem_13361 h.2.1) (aux_sym_9660 h.2.1) hy⟩
  obtain ⟨-, hip, -⟩ := dist_eq_lem_155 (Indep.symm h) (x := aux_sym_9505 W Z') (x' := 0) (y := aux_sym_9505 W Z) (y' := y)
    (aux_lem_13361 h.2.1) (fun _ _ => by rw [aux_sym_876, aux_eq_zero_lem_235])
    (by simpa using aux_lem_13361 h.2.1) (aux_sym_9660 h.2.1) (fun g _ => aux_sym_9332 g) (aux_sym_9660 h.1) hy
  rw [aux_sym_7494 0 y, aux_sym_4274, aux_eq_zero_lem_235, zero_add] at hip
  rw [(aux_sym_9780 h).1, aux_sym_7494, aux_sym_876, hip, aux_sym_876]

end AuxNs985

section Frames

variable {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] {n : ℕ}

private theorem aux_iff_lem_960 (p a b : ℕ) :
    ∀ i : ℕ, a % p ^ i = b % p ^ i ↔ ∀ k < i, a / p ^ k % p = b / p ^ k % p
  | 0 => by simp [Nat.mod_one]
  | i + 1 => by
    have hd := pow_dvd_pow p i.le_succ
    rw [Nat.forall_lt_succ_right, ← aux_iff_lem_960 p a b i]
    refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨h1, h2⟩ => by rw [Nat.mod_pow_succ, Nat.mod_pow_succ, h1, h2]⟩
    · rw [← Nat.mod_mod_of_dvd a hd, h, Nat.mod_mod_of_dvd b hd]
    · rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self b, ← pow_succ, h]

theorem iff_of_zmod_lem_8 {i : ℕ} (hi : i ≤ n) (x y : ZMod (p ^ n)) :
    aux_sym_27 p i x = aux_sym_27 p i y ↔ ∀ k < i, aux_sym_1611 p k x = aux_sym_1611 p k y := by
  simp only [aux_sym_27, aux_sym_1611, ZMod.natCast_eq_natCast_iff']
  exact aux_iff_lem_960 p x.val y.val i

def zmodDef_46 (a : σ → ZMod (p ^ n)) (E : σ → aux_sym_1797 → ZMod (p ^ n)) : aux_sym_1797 → ZMod (p ^ n) := fun ω =>
  (Equiv.ofBijective _ (zmod_bijective_lem_5 n)).symm fun i : Fin n => aux_sym_623 i a E ω

theorem eq_of_zmod_lem_117 (a : σ → ZMod (p ^ n)) (E : σ → aux_sym_1797 → ZMod (p ^ n)) {i : ℕ} (hi : i < n) :
    aux_sym_1611 p i ∘ zmodDef_46 a E = aux_sym_623 i a E :=
  funext fun ω => congrFun ((Equiv.ofBijective _ (zmod_bijective_lem_5 (p := p) n)).apply_symm_apply
    (fun j : Fin n => aux_sym_623 j a E ω)) ⟨i, hi⟩

def AuxNs6494 (E L : σ → aux_sym_1797 → ZMod (p ^ n)) : Prop := ∀ i ≤ n, ∀ ω ω',
  (∀ α, aux_sym_27 p i (E α ω) = aux_sym_27 p i (E α ω')) ↔ ∀ α, aux_sym_27 p i (L α ω) = aux_sym_27 p i (L α ω')

variable [DecidableEq σ] {E L : σ → aux_sym_1797 → ZMod (p ^ n)}

omit [Fintype σ] [DecidableEq σ] in
theorem AuxNs6494.aux_decl_255 (h : AuxNs6494 E L) (ω ω' : aux_sym_1797) :
    (fun α => E α ω) = (fun α => E α ω') ↔ (fun α => L α ω) = fun α => L α ω' := by
  simpa only [eq_of_zmod_lem_193, funext_iff] using h n le_rfl ω ω'

theorem AuxNs6494.aux_sym_4795 (h : AuxNs6494 E L) (hE : AuxNs2909 fun ω α => E α ω) : AuxNs2909 fun ω α => L α ω :=
  hE.aux_lem_15845 h.aux_decl_255

theorem of_matrix_zmod_lem_5 (E : σ → aux_sym_1797 → ZMod (p ^ n)) {g : Matrix σ σ (ZMod (p ^ n))} (hg : IsUnit g) :
    AuxNs6494 E fun α => aux_sym_378 (g α) E := by
  intro i hi ω ω'
  set M := (ZMod.castHom (pow_dvd_pow p hi) (ZMod (p ^ i))).mapMatrix g
  have key : ∀ ω, (fun α => aux_sym_27 p i (aux_sym_378 (g α) E ω)) = M.mulVec fun β => aux_sym_27 p i (E β ω) := by
    intro ω; funext α
    simp only [aux_sym_378, zmod_eq_lem_170 hi, map_sum, map_mul, M, Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply,
      Matrix.map_apply]
  beta_reduce
  rw [← funext_iff, ← funext_iff, key, key, (Matrix.mulVec_injective_of_isUnit (hg.map _)).eq_iff]

theorem zmod_eq_lem_209 (x : ZMod (p ^ (n + 1))) :
    aux_sym_1611 p 0 x = ZMod.castHom (dvd_pow_self p n.succ_ne_zero) (ZMod p) x := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, aux_sym_1611, pow_zero, Nat.div_one]

theorem of_matrix_zmod_lem_7 (E : σ → aux_sym_1797 → ZMod (p ^ (n + 1))) {g : Matrix σ σ (ZMod (p ^ (n + 1)))}
    (hg : IsUnit g) :
    AuxNs6494 E fun α => zmodDef_46 (g α) E := by
  intro i hi ω ω'
  set M := (ZMod.castHom (dvd_pow_self p n.succ_ne_zero) (ZMod p)).mapMatrix g
  have key : ∀ k < n + 1, ∀ ω,
      (fun α => aux_sym_1611 p k (zmodDef_46 (g α) E ω)) = M.mulVec fun β => aux_sym_1611 p k (E β ω) := by
    intro k hk ω; funext α
    rw [← Function.comp_apply (f := aux_sym_1611 p k), eq_of_zmod_lem_117 _ _ hk]
    simp only [aux_sym_623, aux_sym_378, Matrix.mulVec, dotProduct, M, RingHom.mapMatrix_apply, Matrix.map_apply,
      Function.comp, zmod_eq_lem_209]
  have hk : ∀ k < i, ((∀ α, aux_sym_1611 p k (zmodDef_46 (g α) E ω) = aux_sym_1611 p k (zmodDef_46 (g α) E ω')) ↔
      ∀ β, aux_sym_1611 p k (E β ω) = aux_sym_1611 p k (E β ω')) := fun k hki => by
    rw [← funext_iff, ← funext_iff, key k (hki.trans_le hi), key k (hki.trans_le hi)]
    exact (Matrix.mulVec_injective_of_isUnit (hg.map _)).eq_iff
  beta_reduce
  simp only [iff_of_zmod_lem_8 hi]
  exact ⟨fun hE α k hki => (hk k hki).2 (fun β => hE β k hki) α,
    fun hL α k hki => (hk k hki).1 (fun β => hL β k hki) α⟩

theorem aux_sym_8692 (hE : AuxNs2909 fun ω α => E α ω) :
    AuxNs2909 fun ω (a : σ × Fin n) => (aux_sym_1611 p a.2 ∘ E a.1) ω :=
  aux_sym_1069.aux_lem_17925 hE ((Equiv.piCongrRight fun _ =>
    Equiv.ofBijective _ (zmod_bijective_lem_5 (p := p) n)).trans (Equiv.curry _ _ _).symm)

end Frames

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
