module

public import Proofs.Finset.FinsetProdEq6
public import Proofs.Topology.FilterLogFinsetNeZero5

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs4959

def subgroupDef_16 {V : Type} {X : V → Type} (T : (∀ v, X v) → ℚ) :
    Subgroup (∀ v, Equiv.Perm (X v)) where
  carrier := {g | ∀ x, T (fun v => g v (x v)) = T x}
  one_mem' _ := rfl
  mul_mem' hg hh x := (hg _).trans (hh x)
  inv_mem' {g} hg x := by simpa using (hg fun v => (g v)⁻¹ (x v)).symm

def auxDef_11432 {V : Type} {X : V → Type} (T : (∀ v, X v) → ℚ) (v : V) :
    subgroupDef_16 T →* Equiv.Perm (X v) :=
  (Pi.evalMonoidHom _ v).comp (subgroupDef_16 T).subtype

theorem aux_eq_lem_9830 {V : Type} {X Λ : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    {c : ∀ v, X v → Λ v} {T : (∀ v, X v) → ℚ} {n : ℕ} {τ : ∀ v, Λ v → ℕ}
    (σ : Equiv.Perm (Fin n)) (e : Fin n → ∀ v, X v → X v)
    (hT : ∀ k z, T (fun v => e k v (z v)) = T z) (hc : ∀ k v a, c v (e k v a) = c v a)
    (z : ∀ v, Fin n → X v) :
    aux_decl_365 c T n τ (fun v k => e k v (z v (σ k))) = aux_decl_365 c T n τ z := by
  have hn (v) : aux_sym_4293 (c v) (fun k => e k v (z v (σ k))) = aux_sym_4293 (c v) (z v) :=
    (funext fun _ => aux_eq_lem_12276 fun k => by rw [hc]).trans (aux_eq_lem_6420 _ (z v) σ)
  by_cases h : ∀ v, aux_sym_4293 (c v) (z v) = τ v
  · rw [aux_eq_lem_1556 c T fun v => (hn v).trans (h v), aux_eq_lem_1556 c T h, aux_sym_9569, aux_sym_9569]
    simp only [hT]
    exact Equiv.prod_comp σ fun k => T fun v => z v k
  · rw [aux_eq_zero_lem_478 c T h, aux_eq_zero_lem_478 c T fun h' => h fun v => (hn v).symm.trans (h' v)]

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset auxDef_9505} {E : Finset ℝ} {j n : ℕ}
  {s : aux_sym_10109 auxDef_9505 ρ κ} {τ : finsetDef_450 E → κ ⊕ ρ → ℕ}

def auxDef_7377 (g : Equiv.Perm (Fin (2 ^ j))) : Equiv.Perm (finsetDef_84 ρ κ I j) :=
  (Equiv.refl _).prodCongr (g.arrowCongr (Equiv.refl _))

omit [Fintype ρ] [Fintype κ] in
theorem aux_eq_lem_2429 (g : Equiv.Perm (Fin (2 ^ j))) (r : ρ) (i : κ) (ω : aux_sym_8238 I j)
    (v : finsetDef_450 E) :
    auxDef_7377 g (aux_sym_3773 s I E j r i ω v) = aux_sym_3773 s I E j r i (g • ω) v := by
  rcases v with (_ | _) | _ <;> rfl

theorem aux_eq_lem_13086 (g : Equiv.Perm (Fin (2 ^ j))) (z : finsetDef_450 E → finsetDef_84 ρ κ I j) :
    aux_sym_2084 s I E j (fun v => auxDef_7377 g (z v)) = aux_sym_2084 s I E j z := by
  unfold aux_sym_2084
  refine sum_congr rfl fun r _ => sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (MulAction.toPerm (β := aux_sym_8238 I j) g)]
  refine sum_congr rfl fun ω _ => ?_
  classical
  simp only [funext_iff, MulAction.toPerm_apply, ← aux_eq_lem_2429, Equiv.apply_eq_iff_eq]

def move (σ : Equiv.Perm (Fin n)) (g : Fin n → Equiv.Perm (Fin (2 ^ j))) :
    Equiv.Perm (Fin n → finsetDef_84 ρ κ I j) :=
  (σ.symm.arrowCongr (Equiv.refl _)).trans (Equiv.piCongrRight fun k => auxDef_7377 (g k))

theorem aux_mem_lem_1955 (σ : Equiv.Perm (Fin n)) (g : Fin n → Equiv.Perm (Fin (2 ^ j))) :
    (fun _ => move σ g) ∈ subgroupDef_16 (aux_sym_1848 s I E j n τ) := fun x =>
  aux_eq_lem_9830 σ (fun k _ => auxDef_7377 (g k)) (fun k => aux_eq_lem_13086 (g k)) (fun _ _ _ => rfl) x

theorem aux_lem_16621 (b : Bool) {x x' : finsetDef_450 E → Fin n → finsetDef_84 ρ κ I j}
    (hx : aux_sym_1848 s I E j n τ x ≠ 0) (hx' : aux_sym_1848 s I E j n τ x' ≠ 0) :
    ∃ σ g, move σ g (x (.inl b)) = x' (.inl b) := by
  obtain ⟨r, i, ω, ho, rfl⟩ := aux_eq_lem_6876 hx
  obtain ⟨r', i', ω', ho', rfl⟩ := aux_eq_lem_6876 hx'
  obtain ⟨σ, hσ⟩ := aux_eq_lem_290 ((ho.type (.inl b)).trans (ho'.type (.inl b)).symm)
  choose g hg using fun k => MulAction.exists_smul_eq (Equiv.Perm (Fin (2 ^ j))) (ω (σ k)) (ω' k)
  refine ⟨σ, g, funext fun k => ?_⟩
  have e := hσ k
  show auxDef_7377 (g k) (aux_sym_3773 s I E j (r (σ k)) (i (σ k)) (ω (σ k)) (.inl b)) = _
  rw [aux_eq_lem_2429, hg k]
  cases b <;> simp only [aux_sym_204, aux_sym_201, aux_sym_3773, Sum.inl.injEq, Sum.inr.injEq] at e ⊢ <;> rw [e]

omit [Fintype ρ] [Fintype κ] in
theorem aux_eq_lem_9888 {r r' : Fin n → ρ} {i i' : Fin n → κ} {ω ω' : Fin n → aux_sym_8238 I j}
    (h : aux_sym_201 s E r i ω (.inl false) = aux_sym_201 s E r' i' ω' (.inl false)) : i = i' ∧ ω = ω' := by
  have h' := congrFun h
  simp only [aux_sym_201, aux_sym_3773, Prod.mk.injEq, Sum.inl.injEq] at h'
  exact ⟨funext fun k => (h' k).1, funext fun k => aux_sym_8238.aux_injective_lem_363 (h' k).2⟩

omit [Fintype ρ] [Fintype κ] in
theorem aux_eq_lem_9855 {r r' : Fin n → ρ} {i i' : Fin n → κ} {ω ω' : Fin n → aux_sym_8238 I j}
    (h : aux_sym_201 s E r i ω (.inl true) = aux_sym_201 s E r' i' ω' (.inl true)) : r = r' ∧ ω = ω' := by
  have h' := congrFun h
  simp only [aux_sym_201, aux_sym_3773, Prod.mk.injEq, Sum.inr.injEq] at h'
  exact ⟨funext fun k => (h' k).1, funext fun k => aux_sym_8238.aux_injective_lem_363 (h' k).2⟩

theorem aux_sym_6118 (j : ℕ) : 0 < aux_sym_197 j := Real.sqrt_pos.2 (by positivity)

theorem eq_of_finset_lem_378 (E : Finset ℝ) (j : ℕ) (L : ℝ) :
    finsetDef_206 E j L = aux_sym_9918 (fun e : E => e * aux_sym_197 j) L := by
  funext v
  rcases v with (_ | _) | _ <;> rfl

theorem aux_lem_17154 (hmono : ∀ i, Monotone (s.x i)) {M : ℝ} (aux_sym_7333 : 0 ≤ M)
    (hM : ∀ e ∈ E, 0 ≤ e ∧ e ≤ M) (h : aux_sym_1848 s I E j n τ ≠ 0) :
    AuxNs3525 (aux_sym_1848 s I E j n τ) (fun e : E => e * aux_sym_197 j) (M * aux_sym_197 j)
      (subgroupDef_16 (aux_sym_1848 s I E j n τ)) (auxDef_11432 _) := by
  have hw := (aux_sym_6118 j).le
  refine ⟨h, mul_nonneg aux_sym_7333 hw, fun e => ⟨mul_nonneg (hM e e.2).1 hw,
    mul_le_mul_of_nonneg_right (hM e e.2).2 hw⟩, ?_, ?_, fun g => g.2, fun b x x' hx hx' => ?_⟩
  · intro x x' hx hx' ho e
    obtain ⟨r, i, ω, -, rfl⟩ := aux_eq_lem_6876 hx
    obtain ⟨r', i', ω', -, rfl⟩ := aux_eq_lem_6876 hx'
    obtain ⟨rfl, rfl⟩ := aux_eq_lem_9888 ho
    rfl
  · intro x x' hx hx' e e' hee he
    obtain ⟨r, i, ω, -, rfl⟩ := aux_eq_lem_6876 hx
    obtain ⟨r', i', ω', -, rfl⟩ := aux_eq_lem_6876 hx'
    have hle : (e : ℝ) ≤ e' := le_of_mul_le_mul_right hee (aux_sym_6118 j)
    funext k
    have h1 := congrFun he k
    simp only [aux_sym_201, aux_sym_3773, Prod.mk.injEq, Sum.inl.injEq] at h1 ⊢
    obtain ⟨hi, hl⟩ := h1
    rw [hi] at hl ⊢
    exact ⟨rfl, aux_sym_8238.aux_eq_lem_10574 (hmono _ hle) hl⟩
  · obtain ⟨σ, g, e⟩ := aux_lem_16621 b hx hx'
    exact ⟨⟨_, aux_mem_lem_1955 σ g⟩, e⟩

end aux_sym_4249.AuxNs65.AuxNs4959
