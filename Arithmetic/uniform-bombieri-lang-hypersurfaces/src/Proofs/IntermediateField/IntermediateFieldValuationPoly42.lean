import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly119
import Proofs.IntermediateField.IntermediateFieldValuationDerivation51
set_option autoImplicit false

noncomputable section
namespace AuxNs2186.AuxNs5002.C
open Polynomial WithZero aux_sym_9017 AuxNs2186.C Set

theorem aux_sym_10958 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_9242 : aux_sym_9017.auxDef_14280) (aux_sym_1466 : aux_sym_9017.ringHomAlgHomProdDef) (aux_sym_9394 : aux_sym_9017.cardDef_144) (aux_sym_10921 : AuxNs2186.C.auxDef_8799) (aux_sym_4050 : AuxNs2186.W.finsetDef_265) : AuxNs2186.C.auxDef_12463 := by
  classical
  intro k K M _ _ _ _ _ _ _ _ σ _ _ z D y E aux_sym_403 g aux_sym_9634 μ
  have rr := fun m => ((aux_sym_10921 k K aux_sym_403.fg σ z D aux_sym_403).1 μ m).1
  have sp : ∀ (W : Valuation M ℤᵐ⁰) (γ : ℤᵐ⁰) c, (∀ s, W (algebraMap k M s) ≤ 1) → (∀ a ≤ c, ∀ h ∈ aux_sym_6930 D μ a, W (algebraMap K M h * y ^ a) ≤ γ) →
      ∀ f ∈ AuxNs402 D μ y c, W f ≤ γ := fun W γ c o h f m => by
    induction m using Submodule.span_induction with
    | mem f m => obtain ⟨a, l, s, n, rfl⟩ := m; exact h a l s n
    | zero => simp
    | add f f' _ _ a b => exact W.map_add_le a b
    | smul s f _ a => rw [Algebra.smul_def, map_mul]; exact (mul_le_of_le_one_left' (o s)).trans a
  obtain ⟨I, aux_sym_7635, aux_sym_4725, aux_sym_5959⟩ := aux_decl_208 g aux_sym_403 aux_sym_9634
  have h_step_42991 : I y = exp 1 := by simpa using aux_sym_5959 1 one_ne_zero 1
  have q := I.isEquiv_valuation_valuationSubring
  have aux_sym_10120 : ∀ f (c : ℕ), I.valuationSubring.valuation f ≤ I.valuationSubring.valuation y ^ c ↔ I f ≤ exp (c : ℤ) := fun f c => by
    rw [← map_pow, ← q, map_pow, h_step_42991, ← exp_nsmul, nsmul_one]
  have aux_sym_6145 : I y⁻¹ = exp (-1) := by rw [map_inv₀, h_step_42991, exp_neg]
  refine ⟨{O | aux_sym_4506 E (y ^ 2)⁻¹ O ∧ ∀ c, ∀ f ∈ AuxNs402 D μ y c, f ∈ O}, I.valuationSubring, forall_mem_insert.2 ⟨aux_sym_7635, fun O h => h.1⟩,
    ⟨inv_ne_zero (aux_sym_3129 aux_sym_403 aux_sym_9634), q.lt_one_iff_lt_one.1 (by rw [aux_sym_6145, ← exp_zero, exp_lt_exp]; omega), fun a l => (q _ _).1 ((aux_sym_9905 (q.lt_one_iff_lt_one.2 l)).trans aux_sym_6145.ge)⟩,
    fun c f => ⟨fun m => ⟨fun O h => h.2 c f m, (aux_sym_10120 f c).2 (sp I _ c aux_sym_7635.1.2 (fun a l s _ => ?_) f m)⟩, fun ⟨h, l⟩ => ?_⟩⟩
  · by_cases n : s = 0
    · simp [n]
    · rw [aux_sym_5959 s n, exp_le_exp]
      exact_mod_cast l
  obtain ⟨p, rfl⟩ := fin g aux_sym_403 aux_sym_9634 (f := f) fun O a b => h O ⟨a, fun c f m => by
    induction m using Submodule.span_induction with
    | mem f m => obtain ⟨a, -, s, -, rfl⟩ := m; exact aeval_monomial (R := K) y ▸ b (monomial a s)
    | zero => exact zero_mem O
    | add f f' _ _ a b => exact add_mem a b
    | smul s f _ e => rw [Algebra.smul_def]; exact mul_mem (a.1.2 s) e⟩
  have aux_sym_3308 : ∀ P (u : σ → K) i, aux_sym_2744 k P u i → AuxNs2909 P (u i) → ∀ a π, AuxNs2909 P π → aux_sym_6738 D P a (p.coeff a * π ^ (a - a ⌈/⌉ μ P)) 1 := fun P u i d n a π r => by
    obtain ⟨W, aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ := aux_decl_194 g aux_sym_403 aux_sym_9634 aux_sym_7649 aux_sym_1466 d n (μ P)
    have aux_sym_8177 := (aux_sym_1466 k K aux_sym_403.fg σ P u i d).1
    have t : ∀ s a π, AuxNs2909 P π → (aux_sym_6738 D P a (s * π ^ (a - a ⌈/⌉ μ P)) 1 ↔ W (algebraMap K M s * y ^ a) ≤ 1) := fun s a π r => by
      rw [(aux_sym_9394 k K aux_sym_403.fg σ z D aux_sym_403 P aux_sym_8177).2.1 u i _ _ _ d n, one_mul, ← map_pow, aux_sym_9490 s a π r]
    exact (t _ a π r).2 ((aux_sym_2416 p a).trans (h _ ⟨aux_sym_3055, fun c => sp W 1 c aux_sym_3055.1.2 fun a _ s m => (t s a _ n).1 ((rr a s).1 m P aux_sym_8177 _ n)⟩))
  rw [aux_decl_338]
  refine sum_mem fun a m => Submodule.subset_span ⟨a, ?_, _, (rr a _).2 fun P d π r => ?_, rfl⟩
  · have := (aux_sym_4725 p a).trans ((aux_sym_10120 _ c).1 l)
    rw [aux_sym_5959 _ (mem_support_iff.1 m), exp_le_exp] at this
    exact_mod_cast this
  rcases aux_sym_9242 k K aux_sym_403.fg σ z D aux_sym_403 P d with e | ⟨u, i, e, n⟩
  swap
  · exact aux_sym_3308 P u i e n a π r
  cases a with
  | succ a => simpa [add_comm] using (e (p.coeff (a + 1) * π ^ (a + 1 - (a + 1) ⌈/⌉ μ P))).mul ((e 1).pow a)
  | zero =>
    rw [aux_sym_7083, Nat.zero_sub, pow_zero, mul_one, P.valuation_le_one_iff]
    have ex : ∀ j, ∃ w ∈ P, w = z j ∨ w⁻¹ = z j := fun j => (P.mem_or_inv_mem (z j)).elim (fun a => ⟨_, a, .inl rfl⟩) fun a => ⟨_, a, .inr (inv_inv _)⟩
    choose w aux_sym_3055 aux_sym_2416 using ex
    have le : IntermediateField.adjoin k (range z) ≤ IntermediateField.adjoin k (Finset.univ.image w : Set K) := IntermediateField.adjoin_le_iff.2 (range_subset_iff.2 fun j => by
      have : w j ∈ IntermediateField.adjoin k (Finset.univ.image w : Set K) := IntermediateField.subset_adjoin k _ (by simp)
      exact (aux_sym_2416 j).elim (· ▸ this) (· ▸ inv_mem this))
    have := aux_sym_403.fin
    refine aux_sym_4050 k K aux_sym_403.fg σ z D aux_sym_403 (Finset.univ.image w) ⟨fun x => (Algebra.IsAlgebraic.isAlgebraic (R := IntermediateField.adjoin k (range z)) x).ringHom_of_comp_eq
      (IntermediateField.inclusion le).toRingHom (RingHom.id K) (IntermediateField.inclusion le).injective rfl⟩ _ (fun O ⟨_, u, i, t, _⟩ => ?_) P d.2 (by simpa using aux_sym_3055)
    obtain ⟨-, -, ⟨ϖ, s⟩, b, -⟩ := aux_sym_1466 k K aux_sym_403.fg σ O u i t
    have := aux_sym_3308 O _ i (b ϖ s) (by rwa [Function.update_self]) 0 ϖ s
    rwa [aux_sym_7083, Nat.zero_sub, pow_zero, mul_one, O.valuation_le_one_iff] at this
end AuxNs2186.AuxNs5002.C
