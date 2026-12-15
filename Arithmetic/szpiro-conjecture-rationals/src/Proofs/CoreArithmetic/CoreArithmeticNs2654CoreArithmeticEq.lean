module

public import Mathlib

@[expose] public section

open Finset
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs2654

variable {X X' Z Z' G : Type*} [DecidableEq Z] [DecidableEq Z']

theorem core_arithmetic_eq_lem_10666 {s : Finset X} {f : X → Z} {f' : X → Z'} (h : ∀ a ∈ s, ∀ b ∈ s, f a = f b ↔ f' a = f' b) :
    #(s.image f) = #(s.image f') := by
  classical
  have h₁ : #((s.image fun a => (f a, f' a)).image Prod.fst) = #(s.image fun a => (f a, f' a)) := by
    refine card_image_of_injOn ?_
    simp only [coe_image]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ e
    exact Prod.ext e ((h a ha b hb).1 e)
  have h₂ : #((s.image fun a => (f a, f' a)).image Prod.snd) = #(s.image fun a => (f a, f' a)) := by
    refine card_image_of_injOn ?_
    simp only [coe_image]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ e
    exact Prod.ext ((h a ha b hb).2 e) e
  rw [image_image] at h₁ h₂
  exact h₁.trans h₂.symm

variable [Fintype X] [Group G] [MulAction G X]

def ArtinGaloisNs10 (G : Type*) [Group G] [MulAction G X] (L : X → Z) : Prop :=
  ∀ (g : G) ω ω', L (g • ω) = L (g • ω') ↔ L ω = L ω'

def abs_le_lem_6 (L L' : X → Z) (z : Z) : Finset Z := image L {ω | L' ω = z}

theorem core_arithmetic_eq_lem_15336 {L L' : X → Z} (hL : ArtinGaloisNs10 G L) (hL' : ArtinGaloisNs10 G L') (g : G) (ω : X) :
    #(abs_le_lem_6 L L' (L' (g • ω))) = #(abs_le_lem_6 L L' (L' ω)) := by
  classical
  have : ({η | L' η = L' (g • ω)} : Finset X) = image (g • ·) {η | L' η = L' ω} := by
    ext η
    obtain ⟨η, rfl⟩ := MulAction.surjective g η
    simp [hL' g]
  rw [abs_le_lem_6, this, image_image]
  exact core_arithmetic_eq_lem_10666 fun a _ b _ => hL g a b

omit [Group G] [MulAction G X] in
theorem sum_mem_lem_930 {L L' : X → Z} (h : ∀ ω ω', L ω = L ω' → L' ω = L' ω') :
    #(univ.image L) = ∑ z ∈ univ.image L', #(abs_le_lem_6 L L' z) := by
  rw [← card_biUnion]
  · congr 1
    ext z
    simp only [abs_le_lem_6, mem_image, mem_biUnion, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨ω, e⟩ => ⟨_, ⟨ω, rfl⟩, ω, rfl, e⟩, fun ⟨_, _, ω, _, e⟩ => ⟨ω, e⟩⟩
  · intro z _ z' _ coeff_ne_zero_of_val_lem
    refine disjoint_left.2 fun y hy hy' => coeff_ne_zero_of_val_lem ?_
    simp only [abs_le_lem_6, mem_image, mem_filter, mem_univ, true_and] at hy hy'
    obtain ⟨ω, rfl, rfl⟩ := hy
    obtain ⟨ω', rfl, e⟩ := hy'
    exact h _ _ e.symm

omit [DecidableEq Z] in
theorem core_arithmetic_exists_lem_418 (s : Finset Z) : ∃ φ : Z → ℕ, Set.InjOn φ s ∧ ∀ z ∈ s, φ z < #s := by
  classical
  refine ⟨fun z => if hz : z ∈ s then s.equivFin ⟨z, hz⟩ else 0, fun z hz z' hz' e => ?_, fun z hz => by simp [hz]⟩
  simp only [mem_coe.1 hz, mem_coe.1 hz', dite_true] at e
  simpa using s.equivFin.injective (Fin.ext e)

variable [MulAction.IsPretransitive G X] [Nonempty X]

theorem combinatorics_graph_le_lem_132 {L L' : X → Z} (hL : ArtinGaloisNs10 G L) (hL' : ArtinGaloisNs10 G L')
    (h : ∀ ω ω', L ω = L ω' → L' ω = L' ω') :
    ∃ (n : ℕ) (f : X → Fin n), #(univ.image L) = n * #(univ.image L') ∧
      ∀ ω ω', L ω = L ω' ↔ L' ω = L' ω' ∧ f ω = f ω' := by
  obtain ⟨h_step_hyp_41136⟩ := ‹Nonempty X›
  have hn (ω : X) : #(abs_le_lem_6 L L' (L' ω)) = #(abs_le_lem_6 L L' (L' h_step_hyp_41136)) := by
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G h_step_hyp_41136 ω
    exact core_arithmetic_eq_lem_15336 hL hL' g h_step_hyp_41136
  have hmem {ω ω' : X} (e : L' ω = L' ω') : L ω ∈ abs_le_lem_6 L L' (L' ω') := mem_image_of_mem _ (by simpa using e)
  choose φ hφ hlt using fun z => core_arithmetic_exists_lem_418 (abs_le_lem_6 L L' z)
  refine ⟨#(abs_le_lem_6 L L' (L' h_step_hyp_41136)), fun ω => ⟨φ (L' ω) (L ω), hn ω ▸ hlt _ _ (hmem rfl)⟩, ?_, fun ω ω' => ?_⟩
  · rw [sum_mem_lem_930 h, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun z hz => ?_
    obtain ⟨ω, -, rfl⟩ := mem_image.1 hz
    exact hn ω
  · rw [Fin.mk.injEq]
    refine ⟨fun e => ⟨h _ _ e, by rw [h _ _ e, e]⟩, fun ⟨e', e⟩ => ?_⟩
    rw [e'] at e
    exact hφ _ (hmem e') (hmem rfl) e

theorem zmod_eq_of_lin_indep_lem_2 {q : ℕ} (L : Fin (q + 1) → X → Z) (hL : ∀ m, ArtinGaloisNs10 G (L m))
    (h : ∀ (i : Fin q) ω ω', L i.castSucc ω = L i.castSucc ω' → L i.succ ω = L i.succ ω')
    (h0 : Function.Injective (L 0)) (hq : ∀ ω ω', L (Fin.last q) ω = L (Fin.last q) ω') :
    ∃ (n : Fin q → ℕ) (e : X ≃ ∀ i, Fin (n i)),
      (∀ i, #(univ.image (L i.castSucc)) = n i * #(univ.image (L i.succ))) ∧
      ∀ m ω ω', L m ω = L m ω' ↔ ∀ i : Fin q, m ≤ i.castSucc → e ω i = e ω' i := by
  classical
  choose n f hn hf using fun i : Fin q => combinatorics_graph_le_lem_132 (hL i.castSucc) (hL i.succ) (h i)
  have hle (i i' : Fin q) : i.castSucc ≤ i'.castSucc ↔ i' = i ∨ i.succ ≤ i'.castSucc := by
    simp only [Fin.le_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    omega
  have hlast (i : Fin q) : ¬ Fin.last q ≤ i.castSucc := (Fin.castSucc_lt_last i).not_ge
  have val_fld_5684 (ω ω' : X) (m) : L m ω = L m ω' ↔ ∀ i : Fin q, m ≤ i.castSucc → f i ω = f i ω' := by
    induction m using Fin.reverseInduction with
    | last => simp [hq ω ω', hlast]
    | cast i ih => simp only [hf, ih, hle, or_imp, forall_and, forall_eq, and_comm]
  have hcard (m) : #(univ.image (L m)) = ∏ i with m ≤ i.castSucc, n i := by
    induction m using Fin.reverseInduction with
    | last =>
      obtain ⟨h_step_hyp_41136⟩ := ‹Nonempty X›
      rw [filter_false_of_mem fun i _ => hlast i, prod_empty, funext fun ω => hq ω h_step_hyp_41136, image_const univ_nonempty,
        card_singleton]
    | cast i ih =>
      have : univ.filter (fun i' : Fin q => i.castSucc ≤ i'.castSucc) =
          insert i (univ.filter fun i' : Fin q => i.succ ≤ i'.castSucc) := by
        ext i'
        simp only [mem_filter, mem_univ, true_and, mem_insert, hle]
      rw [hn, ih, this, prod_insert (by simp)]
  have hbij : Function.Bijective fun ω i => f i ω := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun ω ω' e => h0 ((val_fld_5684 ω ω' 0).2 fun i _ => congrFun e i), ?_⟩
    rw [← card_univ, ← card_image_of_injective univ h0, hcard]
    simp
  exact ⟨n, Equiv.ofBijective _ hbij, hn, fun m ω ω' => val_fld_5684 ω ω' m⟩

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs2654
