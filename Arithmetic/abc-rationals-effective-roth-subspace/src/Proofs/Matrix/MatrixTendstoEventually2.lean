module

public import Proofs.Euclidean.PrimeEuclideanFilterEq

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65

instance : aux_sym_7389.NeBot := ⟨fun h => by
  have h0 : ∀ᶠ _p in aux_sym_7389, False := h ▸ eventually_bot
  obtain ⟨_, h1⟩ := (eventually_curry_iff.1 h0).exists
  exact h1.exists.elim fun _ h2 => h2⟩

def auxDef_5681 : Ultrafilter (ℕ × ℕ) := Ultrafilter.of aux_sym_7389

structure AuxNs6462 (F : Flat) (I : Finset auxDef_9505) (E : Finset ℝ) where
  Φ : ℕ × ℕ → AuxNs2581 (finsetDef_450 E)
  aux_sym_6103 : ∀ p, 0 < p.1 → (Φ p).G = Flat.aux_sym_9435 (finsetDef_206 E p.2 p.1)
  aux_sym_3134 : ∀ p S, (Φ p).g S = F.g fun v : S => finsetDef_206 E p.2 p.1 v
  le : ∀ p {X : finsetDef_450 E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), Integral T → T ≠ 0 →
    (Φ p).val T ≤ F.val (aux_sym_2072 T (finsetDef_206 E p.2 p.1))
  bdd : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : aux_sym_10109 auxDef_9505 ρ κ), s.AuxNs91 (aux_sym_141 I E) →
    ∃ K : ℝ, ∀ᶠ p in aux_sym_7389, |logFinsetCardDef_15 (Φ p) s I p.2 p.1| ≤ K

open Classical in
def AuxNs6462.q {F : Flat} {I : Finset auxDef_9505} {E : Finset ℝ} (Φ : AuxNs6462 F I E) : auxDef_6965 auxDef_9505 := fun {ρ κ} s =>
  if h : Finite ρ ∧ Finite κ then
    haveI := @Fintype.ofFinite ρ h.1
    haveI := @Fintype.ofFinite κ h.2
    limUnder (auxDef_5681 : Filter (ℕ × ℕ)) fun p => logFinsetCardDef_15 (Φ.Φ p) s I p.2 p.1
  else 0

theorem AuxNs6462.tendsto_nhds_of_finset_lem_2 {F : Flat} {I : Finset auxDef_9505} {E : Finset ℝ} (Φ : AuxNs6462 F I E) {ρ κ : Type} [Fintype ρ]
    [DecidableEq ρ] [Fintype κ] {s : aux_sym_10109 auxDef_9505 ρ κ} (hs : s.AuxNs91 (aux_sym_141 I E)) :
    Tendsto (fun p => logFinsetCardDef_15 (Φ.Φ p) s I p.2 p.1) auxDef_5681 (𝓝 (Φ.q s)) := by
  obtain ⟨K, hK⟩ := Φ.bdd s hs
  have hmem : ∀ᶠ p in (auxDef_5681 : Filter (ℕ × ℕ)), logFinsetCardDef_15 (Φ.Φ p) s I p.2 p.1 ∈ Set.Icc (-K) K :=
    (hK.mono fun _ h => abs_le.1 h).filter_mono (Ultrafilter.of_le _)
  obtain ⟨a, -, ha⟩ := isCompact_Icc.ultrafilter_le_nhds (auxDef_5681.map _) (le_principal_iff.2 hmem)
  have hfin : Finite ρ ∧ Finite κ := ⟨inferInstance, inferInstance⟩
  rw [AuxNs6462.q, dite_eq_left hfin, Subsingleton.elim (@Fintype.ofFinite ρ hfin.1) ‹_›,
    Subsingleton.elim (@Fintype.ofFinite κ hfin.2) ‹_›]
  exact tendsto_nhds_limUnder ⟨a, ha⟩

section aux_sym_8186
variable (I : Finset auxDef_9505) (E : Finset ℝ) (f : auxDef_6965 auxDef_9505)

def matrixDef_257 : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : aux_sym_10109 auxDef_9505 ρ κ) (s' : aux_sym_10109 auxDef_9505 ρ' κ') (p : Matrix ρ' ρ ℤ) (p' : Matrix ρ ρ' ℤ)
  (q : Matrix κ κ' ℤ), s.AuxNs91 (aux_sym_141 I E) → s'.AuxNs91 (aux_sym_141 I E) → p * p' = 1 → p' * p = 1 → s'.v = p * s.v * q →
  (∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) → f s' ≤ f s

def matrixDef_71 : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : aux_sym_10109 auxDef_9505 ρ κ) (u : Matrix ρ κ' ℤ) (s' : aux_sym_10109 auxDef_9505 ρ' κ'), s.AuxNs91 (aux_sym_141 I E) →
  s'.AuxNs91 (aux_sym_141 I E) → (s.aux_sym_55 u s').AuxNs91 (aux_sym_141 I E) → f (s.aux_sym_39 s') ≤ f (s.aux_sym_55 u s')

def auxDef_13423 (ℓ : ℕ) : Prop := ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
  (s : aux_sym_10109 auxDef_9505 ρ κ) (i : κ), s.AuxNs91 (aux_sym_141 I E) → (s.aux_decl_835 i ℓ 1).AuxNs91 (aux_sym_141 I E) → f (s.aux_decl_835 i ℓ 1) = f s

def auxDef_13628 : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : aux_sym_10109 auxDef_9505 ρ κ) (s' : aux_sym_10109 auxDef_9505 ρ' κ') (g : Equiv.Perm (auxDef_77 auxDef_9505)), s.AuxNs91 (aux_sym_141 I E) →
  s'.AuxNs91 (aux_sym_141 I E) → Renaming g I → f ((s.auxDef_11642 (aux_sym_1917.move g)).aux_sym_39 s') = f (s.aux_sym_39 s')

def finsetDef_429 : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : aux_sym_10109 auxDef_9505 ρ κ) (s' : aux_sym_10109 auxDef_9505 ρ' κ') (I₁ I₂ : Finset auxDef_9505) (x' : aux_sym_1917 auxDef_9505),
  s.AuxNs91 (aux_sym_141 I E) → s'.AuxNs91 (aux_sym_141 I E) → s.aux_sym_7508 I₁ → aux_sym_141 I E x' → x'.AuxNs6217 I₂ → Disjoint I₁ I₂ →
  I₁ ⊆ I → I₂ ⊆ I → f ((s.auxDef_11642 fun x => x.add x').aux_sym_39 s') = f (s.aux_sym_39 s')

def cardDef_49 : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : aux_sym_10109 auxDef_9505 ρ κ) (s' : aux_sym_10109 auxDef_9505 ρ' κ') (c : ℝ), s.AuxNs91 (aux_sym_141 I E) → s'.AuxNs91 (aux_sym_141 I E) →
  f ((s.aux_sym_2890 fun i => s.β i + c).aux_sym_39 s') = f (s.aux_sym_39 s') + Fintype.card ρ * c

def auxDef_11615 : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : aux_sym_10109 auxDef_9505 ρ κ) (s' : aux_sym_10109 auxDef_9505 ρ' κ'), s.AuxNs91 (aux_sym_141 I E) → s'.AuxNs91 (aux_sym_141 I E) →
  f (s.aux_sym_39 s') ≤ f s + f s'

def auxDef_4622 : Prop := ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : aux_sym_10109 auxDef_9505 ρ κ),
  s.AuxNs91 (aux_sym_141 I E) → f (s.aux_sym_39 s) = 2 * f s

def auxDef_8683 : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : aux_sym_10109 auxDef_9505 ρ κ) (s' : aux_sym_10109 auxDef_9505 ρ' κ'), s.AuxNs91 (aux_sym_141 I E) → s'.AuxNs91 (aux_sym_141 I E) →
  f (s.aux_sym_39 s') = f s + f s'

def sumDef_174 : Prop := ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (x : ρ → aux_sym_1917 auxDef_9505) (β : ρ → ℝ),
  (∀ j, aux_sym_141 I E (x j)) → f (aux_sym_10109.aux_decl_431 x β) = ∑ j, β j

def auxDef_982 (J : auxDef_6965 auxDef_9505) : Prop := ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : aux_sym_10109 auxDef_9505 ρ κ),
  s.AuxNs91 (aux_sym_141 I E) → f s ≤ J s

def logFinsetSumDef_16 (J : auxDef_6965 auxDef_9505) (P : Finset ℕ) (Δ : ℕ → auxDef_6965 auxDef_9505) : Prop :=
  ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : aux_sym_10109 auxDef_9505 ρ κ), s.AuxNs91 (aux_sym_141 I E) →
    ∀ ε > 0, ∃ sh w, sumDef_25 J s sh ∧ MatrixSumStruct2 s.v sh w ∧
      ∑ ℓ ∈ P, Real.log ℓ * (J s - Δ ℓ s) ≤ matrixLogSumDef s.v w + ε

structure AuxStruct60 (J : auxDef_6965 auxDef_9505) (ℓ : ℕ) : Prop where
  mono : matrixDef_257 I E f
  aux_sym_9805 : matrixDef_71 I E f
  prime : auxDef_13423 I E f ℓ
  move : auxDef_13628 I E f
  context : finsetDef_429 I E f
  raise : cardDef_49 I E f
  le : auxDef_982 I E f J
end aux_sym_8186

end aux_sym_4249.AuxNs65
