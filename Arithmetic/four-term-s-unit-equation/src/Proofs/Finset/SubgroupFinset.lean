module

public import Proofs.Finset.FinsetProdEq2
public import Proofs.Topology.FilterLogFinsetEq3

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs4959

def subgroupDef_16 {V : Type} {X : V → Type} (T : (∀ v, X v) → ℚ) : Subgroup (∀ v, Equiv.Perm (X v)) where
  carrier := {g | ∀ x, T (fun v => g v (x v)) = T x}
  one_mem' _ := rfl
  mul_mem' hg hh x := (hg _).trans (hh x)
  inv_mem' {g} hg x := by simpa using (hg fun v => (g v)⁻¹ (x v)).symm

def auxDef_11432 {V : Type} {X : V → Type} (T : (∀ v, X v) → ℚ) (v : V) : subgroupDef_16 T →* Equiv.Perm (X v) :=
  (Pi.evalMonoidHom _ v).comp (subgroupDef_16 T).subtype

theorem aux_eq_lem_9830 {V : Type} {X Λ : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    {c : ∀ v, X v → Λ v} {T : (∀ v, X v) → ℚ} {n : ℕ} {τ : ∀ v, Λ v → ℕ} (σ : Equiv.Perm (Fin n))
    (e : Fin n → ∀ v, X v → X v) (hT : ∀ k z, T (fun v => e k v (z v)) = T z) (hc : ∀ k v a, c v (e k v a) = c v a)
    (z : ∀ v, Fin n → X v) : aux_decl_365 c T n τ (fun v k => e k v (z v (σ k))) = aux_decl_365 c T n τ z := by
  have h_step_45713 (v : V) : aux_sym_4293 (c v) (fun k => e k v (z v (σ k))) = aux_sym_4293 (c v) (z v) := by
    rw [← aux_eq_lem_6420 (c v) (z v) σ]
    exact funext fun _ => aux_eq_lem_12276 fun k => by rw [hc]
  by_cases h : ∀ v, aux_sym_4293 (c v) (z v) = τ v
  · rw [aux_eq_lem_1556 _ _ h, aux_eq_lem_1556 _ _ fun v => (h_step_45713 v).trans (h v), aux_sym_9569, aux_sym_9569,
      ← σ.prod_comp univ (fun k => T fun v => z v k) (by simp)]
    exact prod_congr rfl fun k _ => hT k fun v => z v (σ k)
  · rw [aux_eq_zero_lem_478 _ _ h, aux_eq_zero_lem_478 _ _ fun h' => h fun v => (h_step_45713 v).symm.trans (h' v)]

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset auxDef_9505} {E : Finset ℝ} {j n : ℕ}
  {s : aux_sym_10109 auxDef_9505 ρ κ} {τ : finsetDef_450 E → κ ⊕ ρ → ℕ}

def auxDef_7377 (g : Equiv.Perm (Fin (2 ^ j))) : Equiv.Perm (finsetDef_84 ρ κ I j) :=
  (Equiv.refl _).prodCongr (g.arrowCongr (Equiv.refl _))

omit [Fintype ρ] [Fintype κ] in
theorem aux_eq_lem_2429 (g : Equiv.Perm (Fin (2 ^ j))) (r : ρ) (i : κ) (ω : aux_sym_8238 I j) (v : finsetDef_450 E) :
    auxDef_7377 g (aux_sym_3773 s I E j r i ω v) = aux_sym_3773 s I E j r i (g • ω) v := by
  rcases v with (_ | _) | _ <;> rfl

theorem aux_eq_lem_13086 (g : Equiv.Perm (Fin (2 ^ j))) (z : finsetDef_450 E → finsetDef_84 ρ κ I j) :
    aux_sym_2084 s I E j (fun v => auxDef_7377 g (z v)) = aux_sym_2084 s I E j z := by
  refine sum_congr rfl fun r _ => sum_congr rfl fun i _ => ?_
  refine (Fintype.sum_equiv (MulAction.toPerm g) _ _ fun ω => ?_).symm
  have h : z = aux_sym_3773 s I E j r i ω ↔ (fun v => auxDef_7377 g (z v)) = aux_sym_3773 s I E j r i (g • ω) := by
    simp only [funext_iff, ← aux_eq_lem_2429, Equiv.apply_eq_iff_eq]
  by_cases hz : z = aux_sym_3773 s I E j r i ω
  · exact (ite_eq_left hz).trans (ite_eq_left (h.1 hz)).symm
  · exact (ite_eq_right hz).trans (ite_eq_right (mt h.2 hz)).symm

def move (σ : Equiv.Perm (Fin n)) (g : Fin n → Equiv.Perm (Fin (2 ^ j))) : Equiv.Perm (Fin n → finsetDef_84 ρ κ I j) :=
  (σ.symm.arrowCongr (Equiv.refl _)).trans (Equiv.piCongrRight fun k => auxDef_7377 (g k))

theorem aux_mem_lem_1955 (σ : Equiv.Perm (Fin n)) (g : Fin n → Equiv.Perm (Fin (2 ^ j))) :
    (fun _ => move σ g) ∈ subgroupDef_16 (aux_sym_1848 s I E j n τ) :=
  aux_eq_lem_9830 σ (fun k _ => auxDef_7377 (g k)) (fun k => aux_eq_lem_13086 (g k)) fun _ _ _ => rfl

omit [Fintype ρ] [Fintype κ] in
theorem aux_lem_7856 (σ : Equiv.Perm (Fin n)) (g : Fin n → Equiv.Perm (Fin (2 ^ j))) (r : Fin n → ρ) (i : Fin n → κ)
    (ω : Fin n → aux_sym_8238 I j) (v : finsetDef_450 E) : move σ g (aux_sym_201 s E r i ω v) =
      aux_sym_201 s E (fun k => r (σ k)) (fun k => i (σ k)) (fun k => g k • ω (σ k)) v :=
  funext fun _ => aux_eq_lem_2429 ..

theorem aux_lem_16621 (b : Bool) {x x' : finsetDef_450 E → Fin n → finsetDef_84 ρ κ I j} (hx : aux_sym_1848 s I E j n τ x ≠ 0)
    (hx' : aux_sym_1848 s I E j n τ x' ≠ 0) : ∃ σ g, move σ g (x (.inl b)) = x' (.inl b) := by
  obtain ⟨r, i, ω, ho, rfl⟩ := aux_eq_lem_6876 hx
  obtain ⟨r', i', ω', ho', rfl⟩ := aux_eq_lem_6876 hx'
  obtain ⟨σ, hσ⟩ := aux_eq_lem_290 ((ho.type (.inl b)).trans (ho'.type (.inl b)).symm)
  choose g hg using fun k => MulAction.exists_smul_eq (Equiv.Perm (Fin (2 ^ j))) (ω (σ k)) (ω' k)
  refine ⟨σ, g, (aux_lem_7856 ..).trans (funext fun k => ?_)⟩
  have hk := hσ k
  rcases b with _ | _ <;> simp only [aux_sym_204] at hk <;> simp only [aux_sym_201, aux_sym_3773, hg, hk]

omit [Fintype ρ] [Fintype κ] in
theorem aux_eq_lem_9888 {r r' : Fin n → ρ} {i i' : Fin n → κ} {ω ω' : Fin n → aux_sym_8238 I j}
    (h : aux_sym_201 s E r i ω (.inl false) = aux_sym_201 s E r' i' ω' (.inl false)) : i = i' ∧ ω = ω' := by
  simp only [funext_iff, aux_sym_201, aux_sym_3773, Prod.mk.injEq, Sum.inl.injEq] at h
  exact ⟨funext fun k => (h k).1, funext fun k => aux_sym_8238.aux_injective_lem_363 (funext (h k).2)⟩

omit [Fintype ρ] [Fintype κ] in
theorem aux_eq_lem_9855 {r r' : Fin n → ρ} {i i' : Fin n → κ} {ω ω' : Fin n → aux_sym_8238 I j}
    (h : aux_sym_201 s E r i ω (.inl true) = aux_sym_201 s E r' i' ω' (.inl true)) : r = r' ∧ ω = ω' := by
  simp only [funext_iff, aux_sym_201, aux_sym_3773, Prod.mk.injEq, Sum.inr.injEq] at h
  exact ⟨funext fun k => (h k).1, funext fun k => aux_sym_8238.aux_injective_lem_363 (funext (h k).2)⟩

theorem aux_sym_6118 (j : ℕ) : 0 < aux_sym_197 j := Real.sqrt_pos.2 (by positivity)

theorem eq_of_finset_lem_378 (E : Finset ℝ) (j : ℕ) (L : ℝ) : finsetDef_206 E j L = aux_sym_9918 (fun e : E => e * aux_sym_197 j) L := by
  funext v
  rcases v with (_ | _) | _ <;> rfl

theorem aux_lem_17154 (hmono : ∀ i, Monotone (s.x i)) {M : ℝ} (aux_sym_7333 : 0 ≤ M) (hM : ∀ e ∈ E, 0 ≤ e ∧ e ≤ M)
    (h : aux_sym_1848 s I E j n τ ≠ 0) : AuxNs3525 (aux_sym_1848 s I E j n τ) (fun e : E => e * aux_sym_197 j) (M * aux_sym_197 j)
      (subgroupDef_16 (aux_sym_1848 s I E j n τ)) (auxDef_11432 _) where
  ne := h
  aux_sym_7105 := mul_nonneg aux_sym_7333 (aux_sym_6118 j).le
  range e := ⟨mul_nonneg (hM e e.2).1 (aux_sym_6118 j).le, mul_le_mul_of_nonneg_right (hM e e.2).2 (aux_sym_6118 j).le⟩
  aux_sym_724 x x' hx hx' ho e := by
    obtain ⟨r, i, ω, -, rfl⟩ := aux_eq_lem_6876 hx
    obtain ⟨r', i', ω', -, rfl⟩ := aux_eq_lem_6876 hx'
    obtain ⟨rfl, rfl⟩ := aux_eq_lem_9888 ho
    rfl
  chain x x' hx hx' e e' hee he := by
    obtain ⟨r, i, ω, -, rfl⟩ := aux_eq_lem_6876 hx
    obtain ⟨r', i', ω', -, rfl⟩ := aux_eq_lem_6876 hx'
    funext k
    obtain ⟨hi, hl⟩ := Prod.mk.inj (congrFun he k)
    obtain hi : i k = i' k := Sum.inl_injective hi
    rw [← hi] at hl
    simp only [aux_sym_201, aux_sym_3773, ← hi]
    rw [aux_sym_8238.aux_eq_lem_10574 (hmono _ (le_of_mul_le_mul_right hee (aux_sym_6118 j))) hl]
  inv g := g.2
  trans b _ _ hx hx' :=
    let ⟨σ, g, hg⟩ := aux_lem_16621 b hx hx'
    ⟨⟨_, aux_mem_lem_1955 σ g⟩, hg⟩

end aux_sym_4249.AuxNs65.AuxNs4959
