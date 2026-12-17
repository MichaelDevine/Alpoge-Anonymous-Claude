module
public import Proofs.Submodule.SubmoduleLinearMapZmod19
import Proofs.Measure.MeasurableMeasureRingHom

@[expose] public section
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_1256
variable {p n : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ]
  {E : σ × Bool → aux_sym_1797 → ZMod (p ^ n)}

theorem of_zmod_lem_24 {τ : Type} [Fintype τ] [DecidableEq τ] {E : τ → aux_sym_1797 → ZMod (p ^ n)}
    (hE : AuxNs2909 fun ω α => E α ω) {k : τ → ℕ} (hk : ∀ α, k α ≤ n) :
    AuxNs2909 fun ω α => aux_sym_27 p (k α) (E α ω) :=
  hE.comp <| aux_lem_30302 (AddMonoidHom.mk' (fun (x : τ → ZMod (p ^ n)) α => aux_sym_27 p (k α) (x α))
    fun _ _ => funext fun α => aux_sym_3771 (hk α) _ _) fun c => ⟨fun α => (c α).val, funext fun α => by
      simp [zmod_eq_lem_170 (hk α)]⟩

theorem of_zmod_lem_224 (hE : AuxNs2909 fun ω α => E α ω) (β : σ) (y : ZMod (p ^ n)) :
    AuxNs2909 fun ω (_ : Unit) => (E (β, false) + y • E (β, true)) ω :=
  hE.comp <| aux_lem_30302 (AddMonoidHom.mk'
    (fun (x : σ × Bool → ZMod (p ^ n)) (_ : Unit) => x (β, false) + y • x (β, true))
    fun _ _ => funext fun _ => by simp only [Pi.add_apply, smul_add]; abel)
    fun c => ⟨Pi.single (β, false) (c ()), funext fun _ => by simp⟩

theorem aux_lem_27515 (hE : AuxNs2909 fun ω α => E α ω) (β : σ) : AuxNs2909 fun ω (_ : Unit) => E (β, true) ω :=
  ((aux_iff_lem_1763.1 hE).1 (β, true)).comp (aux_lem_18682 (Equiv.funUnique Unit _).symm)

theorem aux_lem_24768 {j : σ → ℕ} (hj : ∀ β, j β < n) (hE : AuxNs2909 fun ω α => E α ω) :
    ∃ (ι : σ → ℕ ↪ ℕ) (g : auxDef_4947), (∀ β β' l l', ι β l = ι β' l' → β = β') ∧
      ∀ β b, aux_decl_574 g (aux_sym_271 (p ^ (j β + 1)) (ι β (Bool.toNat b))) = aux_sym_27 p (j β + 1) ∘ E (β, b) := by
  let c := Fintype.equivFin σ
  have hc : ∀ {β β'}, (c β : ℕ) = c β' → β = β' := fun h => c.injective (Fin.ext h)
  let ι : σ → ℕ ↪ ℕ := fun β => ⟨Nat.pair (c β), fun _ _ h => (Nat.pair_eq_pair.1 h).2⟩
  let idx : σ × Bool ↪ ℕ := ⟨fun α => ι α.1 α.2.toNat, fun ⟨_, b⟩ ⟨_, b'⟩ h => by
    obtain ⟨h₁, h₂⟩ := Nat.pair_eq_pair.1 h; cases hc h₁; cases b <;> cases b' <;> simp_all⟩
  have names := AuxNs1028.AuxNs1506.aux_lem_27706 (fun α : σ × Bool => p ^ (j α.1 + 1))
    (fun _ => (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (by omega) p)) idx
  have aux_sym_6569 := of_zmod_lem_24 hE (k := fun α => j α.1 + 1) fun α => hj α.1
  obtain ⟨g, hg⟩ := conj' names.1 aux_sym_6569.1 (aux_sym_1069.aux_lem_22646 names aux_sym_6569)
  exact ⟨ι, g, fun _ _ _ _ h => hc (Nat.pair_eq_pair.1 h).1,
    fun β b => funext fun ω => congrFun (congrFun hg ω) (β, b)⟩

omit [Fact p.Prime] in
theorem aux_lem_23406 {ι ι' : ℕ ↪ ℕ} (h : ∀ l l', ι l ≠ ι' l') (q q' d d' : ℕ) :
    Disjoint (finsetDef_233 q ι d) (finsetDef_233 q' ι' d') :=
  Finset.disjoint_left.2 fun _ hx hx' => by
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨l', -, e⟩ := Finset.mem_image.1 hx'
    exact h l l' (congrArg Prod.snd e).symm

variable {m : ℕ}
theorem aux_lem_21015 {a : aux_sym_7019 p m} {l : ℕ} (h : a l = 1) : auxDef_11798 a :=
  aux_iff_lem_491.2 fun zero => by
    have := DFunLike.congr_fun zero l
    simp [zmodDef_53, h, aux_sym_1611, ZMod.val_one_eq_one_mod,
      Nat.mod_eq_of_lt (Nat.one_lt_pow m.succ_ne_zero (Fact.out : p.Prime).one_lt)] at this

theorem of_zmod_lem_17 (y : ZMod (p ^ (m + 1))) : auxDef_11798 (aux_sym_253 0 + y • aux_sym_253 1 : aux_sym_7019 p m) :=
  aux_lem_21015 (l := 0) (by simp [aux_sym_253])

theorem aux_lem_16165 : auxDef_11798 (aux_sym_253 1 : aux_sym_7019 p m) :=
  aux_lem_21015 (l := 1) (by simp [aux_sym_253])

end aux_sym_4249.AuxNs4096
