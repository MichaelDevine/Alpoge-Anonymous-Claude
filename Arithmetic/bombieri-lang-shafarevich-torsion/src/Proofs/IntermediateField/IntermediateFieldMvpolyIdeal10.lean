import Proofs.IntermediateField.IntermediateFieldMvpolyPoly34

set_option autoImplicit false
noncomputable section
namespace aux_sym_10601.W
open MvPolynomial IntermediateField aux_sym_10583 Filter

def aux_decl_224 {Ω : Type} [Field Ω] [Algebra ℂ Ω] (X : Set Ω) : IntermediateField ℂ Ω := (algebraicClosure (adjoin ℂ X) Ω).restrictScalars ℂ
structure aux_sym_6412 {Ω : Type} [Field Ω] [Algebra ℂ Ω] (s : Ω ≃ₐ[ℂ] Ω) (d : ℕ) (K : IntermediateField ℂ Ω) where
  b : ℕ
  S : aux_sym_10109 ℂ
  y : S.ι → Ω
  deg : 0 < b ∧ S.d = d ^ b
  on : S.aux_sym_7508 y ∧ y ≠ 0 ∧ aux_sym_79 ℂ (aux_sym_138 y) + 1 = S.n ∧ aux_decl_224 (aux_sym_138 y) = K
  step : ∃ c : Ω, (s ^ b) ∘ y = c • S.aux_sym_387 y
structure aux_sym_7815 where
  Ω : Type
  [aux_sym_4696 : Field Ω]
  [alg : Algebra ℂ Ω]
  [acl : IsAlgClosed Ω]
  s : Ω ≃ₐ[ℂ] Ω
  d : ℕ
  aux_sym_7269 : Nonempty (aux_sym_6412 s d ⊤)
attribute [instance] aux_sym_7815.aux_sym_4696 aux_sym_7815.alg aux_sym_7815.acl
abbrev aux_sym_7815.F (W : aux_sym_7815) := IntermediateField ℂ W.Ω
abbrev aux_sym_7815.V (W : aux_sym_7815) := ValuationSubring W.Ω
abbrev aux_sym_4554 := ∀ (ι : Type) [Fintype ι], (ι → ℂ) → ℝ
section
variable {W : aux_sym_7815} (h : aux_sym_4554) (O : W.V) (K T : W.F)
def AuxStruct325 : Prop := aux_decl_224 (K : Set W.Ω) = K ∧ ∃ b, 0 < b ∧ ∀ a, (W.s ^ b) a ∈ K ↔ a ∈ K
def aux_sym_7125 : ℕ := (Algebra.trdeg ℂ K).toNat
def auxDef_2239 {ι : Type} (y : ι → W.Ω) (D : Ideal (MvPolynomial ι ℂ)) : Prop := ∃ j, y j ≠ 0 ∧ auxDef_1495 O (fun i => y i / y j) D
def aux_sym_9049 (j : ℕ) : Prop := ∀ (m : aux_sym_6412 W.s W.d K) D, auxDef_2239 O m.y D → Algebra.trdeg ℂ (m.S.R ⧸ D) = j
def AuxNs235 : Prop := Over ℂ O ∧ ∀ Z : Finset W.Ω, 0 ∉ Z → ∀ b, 0 < b → ∃ j, ∀ a ∈ Z, O.valuation ((W.s ^ (b * j)) a) = 1
def complexEventuallyFilterDef_8 {K : W.F} (m : aux_sym_6412 W.s W.d K) : Prop := ∀ D, auxDef_2239 O m.y D → ∀ ε > (0 : ℝ), ∀ g ∉ D, ∃ x : m.S.ι → ℂ,
  D ≤ aux_sym_407 ℂ x ∧ eval x g ≠ 0 ∧ ∀ᶠ l in atTop, h _ (m.S.aux_sym_387^[l] x) ≤ ε * m.S.d ^ l
def aux_sym_270 : Prop := AuxNs235 O ∧ ∀ (K : W.F) (m : aux_sym_6412 W.s W.d K), complexEventuallyFilterDef_8 h O m
def aux_sym_305 : Prop := ∃ j j', aux_sym_9049 O K j ∧ aux_sym_9049 O T j' ∧ j' + aux_sym_7125 K = j + aux_sym_7125 T
def auxDef_62 : Prop := AuxStruct325 K ∧ AuxStruct325 T ∧ K < T ∧ ∀ K', AuxStruct325 K' → K < K' → ¬ K' < T
def auxDef_5644 : Prop := ∀ K, AuxStruct325 K → K < T → ¬ aux_sym_305 O K T
def idealAlgHomComplexDef_2 {T : W.F} (m : aux_sym_6412 W.s W.d T) : Prop := ∀ Z : Finset W.Ω, 0 ∉ Z → ↑Z ⊆ (T : Set W.Ω) → ∃ (V : W.V) (σ : W.Ω ≃ₐ[ℂ] W.Ω) (n : ℕ) (D : Ideal m.S.R),
  (∀ a ∈ K, a ∈ V ∧ σ a = a) ∧ (∀ a ∈ aux_sym_138 m.y, σ ((W.s ^ (m.b * n)) a) = (W.s ^ (m.b * n)) a) ∧ auxDef_2239 V m.y D ∧
    Algebra.trdeg ℂ (m.S.R ⧸ D) + 2 = m.S.n ∧ (∀ a ∈ Z, V.valuation a = 1 ∧ V.valuation (σ a) = 1) ∧
      ¬ auxDef_13906 V (adjoin ℂ (aux_sym_138 m.y)) (adjoin ℂ (aux_sym_138 (σ ∘ m.y)))
def auxDef_1317 : Prop := ∀ m : aux_sym_6412 W.s W.d T, idealAlgHomComplexDef_2 K m
def AuxNs3073 (F : W.F) (b : ℕ) : Prop := F.FG ∧ 0 < b ∧ ∀ a ∈ F, (W.s ^ b) a ∈ F
def aux_sym_1905 : Prop := AuxStruct325 K ∧ AuxStruct325 T ∧ ∃ u ∉ K, T = aux_decl_224 (insert u K) ∧ ∃ b, (∃ F, AuxNs3073 F b ∧ u ∈ F) ∧ (∀ a, (W.s ^ b) a ∈ K ↔ a ∈ K) ∧ (W.s ^ b) u / u ^ W.d ^ b ∈ K
end
abbrev aux_sym_10576 := ∀ W : aux_sym_7815, W.F → Prop
variable (H : aux_sym_10576) (h : aux_sym_4554)
def auxDef_10583 {W : aux_sym_7815} (K T : W.F) : Prop := AuxStruct325 K ∧ K ≤ T ∧ H W K ∧ ∀ K' ≤ T, H W K' → K' ≤ K

def auxDef_229 : Prop := ∀ (W : aux_sym_7815) (K F : W.F) (b : ℕ), AuxStruct325 K → F ≤ K → F.FG → 0 < b → (∀ a ∈ F, (W.s ^ b) a ∈ F) →
  ∀ (n : ℕ) (K' : Fin n → W.F) (m' : ∀ i, aux_sym_6412 W.s W.d (K' i)), (∀ i, K' i ≤ K) →
  ∃ m : aux_sym_6412 W.s W.d K, b ∣ m.b ∧ F ≤ adjoin ℂ (aux_sym_138 m.y) ∧ ∀ i, (m' i).b ∣ m.b ∧ ∀ (V : W.V) D, auxDef_2239 V m.y D → ∃ (e : ℕ) (P : (m' i).S.ι → m.S.R) (c : W.Ω), (∀ j, (P j).IsHomogeneous e) ∧
    (∃ j, P j ∉ D) ∧ (m' i).y = c • fun j => aeval m.y (P j)
def auxDef_12031 : Prop := ∀ (W : aux_sym_7815) (K T : W.F), AuxStruct325 K → AuxStruct325 T → (K < T → aux_sym_7125 K < aux_sym_7125 T) ∧ ∀ O, AuxNs235 O → (∃! j, aux_sym_9049 O K j) ∧
  (K ≤ T → ∀ j j', aux_sym_9049 O K j → aux_sym_9049 O T j' → j ≤ j' ∧ j' + aux_sym_7125 K ≤ j + aux_sym_7125 T)
def auxDef_12204 : Prop := ∀ (W : aux_sym_7815) (K T : W.F) (m : aux_sym_6412 W.s W.d T), AuxStruct325 K → K ≤ T → idealAlgHomComplexDef_2 K m → auxDef_1317 K T
def auxDef_12337 : Prop := ∀ W : aux_sym_7815, {K : W.F | AuxStruct325 K}.Countable
def auxDef_12987 : Prop := ∀ (W : aux_sym_7815) (T : W.F), AuxStruct325 T → ∃ K, auxDef_10583 H K T
def auxDef_4486 : Prop := ∀ (W : aux_sym_7815) (K T : W.F), H W K → aux_sym_1905 K T → H W T
def auxDef_6 : Prop := ∀ W : aux_sym_7815, H W ⊥ ∧ ∀ K, H W K → AuxStruct325 K
def auxDef_14198 : Prop := ∀ (W : aux_sym_7815) (K T : W.F), auxDef_62 K T → ¬ auxDef_1317 K T → (∀ K' ≤ T, H W K' → K' ≤ K) → aux_sym_1905 K T
def complexDef_416 : Prop := ∀ (W : aux_sym_7815) (K T : W.F), aux_sym_1905 K T → ∃ (u : W.Ω) (b n : ℕ) (a a' : Fin n → W.Ω), u ∉ K ∧ T = aux_decl_224 (insert u K) ∧ 0 < b ∧ a ≠ 0 ∧ a' ≠ 0 ∧
  (∀ i, a i ∈ K ∧ a' i ∈ K) ∧ (∀ x, (W.s ^ b) x ∈ K ↔ x ∈ K) ∧ (W.s ^ b) u / u ^ W.d ^ b ∈ K ∧ ∀ V : W.V, Over ℂ V →
    V.valuation ((W.s ^ b) u) * aux_sym_9734 V ((W.s ^ b) ∘ a') * aux_sym_9734 V a ^ W.d ^ b = (V.valuation u * aux_sym_9734 V a') ^ W.d ^ b * aux_sym_9734 V ((W.s ^ b) ∘ a)
def AuxNs189 : Prop := ∀ (W : aux_sym_7815) (O : W.V) (T : W.F), aux_sym_270 h O → AuxStruct325 T → aux_sym_9049 O T 0 → aux_sym_7125 T = 0
def auxDef_10267 : Prop := ∀ (W : aux_sym_7815) (O : W.V) (K₀ K T : W.F), aux_sym_270 h O → auxDef_62 K T → auxDef_10583 H K₀ K → aux_sym_305 O K₀ K → auxDef_5644 O T → ¬ auxDef_1317 K T
def auxDef_2880 (n : ℕ) : Prop := ∀ (W : aux_sym_7815) (O : W.V) (K₀ T : W.F), aux_sym_270 h O → AuxStruct325 T → aux_sym_7125 T = n → auxDef_10583 H K₀ T → aux_sym_305 O K₀ T
def AuxNs6134 : Prop := ∀ (W : aux_sym_7815) (O : W.V) (K' K T : W.F), aux_sym_270 h O → aux_sym_1905 K' K → aux_sym_1905 K T → aux_sym_305 O K' K → ¬ auxDef_5644 O T
def aux_sym_5329 : Prop := auxDef_10267 H h → ∀ (W : aux_sym_7815) (O : W.V) (K' K T : W.F), (∀ n < aux_sym_7125 T, auxDef_2880 H h n) → aux_sym_270 h O → auxDef_62 K' K → auxDef_1317 K' K →
  (∀ K₁ ≤ K, H W K₁ → K₁ ≤ K') → aux_sym_1905 K T → aux_sym_305 O K' K → ¬ auxDef_5644 O T

section join
variable {H h} (aux_sym_5846 : auxDef_12031) {W : aux_sym_7815} {O : W.V} (o : AuxNs235 O)
include aux_sym_5846
theorem aux_le_lem_10440 {K T : W.F} (k : AuxStruct325 K) (t : AuxStruct325 T) (l : K < T) : ∃ K', K ≤ K' ∧ auxDef_62 K' T := by
  obtain ⟨_, ⟨K', ⟨a, b, c⟩, rfl⟩, m⟩ := Set.exists_max_image (aux_sym_7125 '' {K' | AuxStruct325 K' ∧ K ≤ K' ∧ K' < T}) id
    ((Set.finite_lt_nat (aux_sym_7125 T)).subset (by rintro _ ⟨x, ⟨a, -, c⟩, rfl⟩; exact (aux_sym_5846 W x T a t).1 c)) ⟨_, K, ⟨k, le_rfl, l⟩, rfl⟩
  exact ⟨K', b, a, t, c, fun x p q r => (m _ ⟨x, ⟨p, b.trans q.le, r⟩, rfl⟩).not_gt ((aux_sym_5846 W K' x a p).1 q)⟩
include o
theorem aux_sym_305.trans {A B C : W.F} (b : AuxStruct325 B) : aux_sym_305 O A B → aux_sym_305 O B C → aux_sym_305 O A C := by
  rintro ⟨i, j, p, q, e⟩ ⟨j', k, q', r, e'⟩
  obtain rfl := ((aux_sym_5846 W B B b b).2 O o).1.unique q q'
  exact ⟨i, k, p, r, by omega⟩
theorem aux_sym_305.up {A B C : W.F} (a : AuxStruct325 A) (b : AuxStruct325 B) (c : AuxStruct325 C) (aux_sym_1303 : A ≤ B) (aux_sym_10091 : B ≤ C) : aux_sym_305 O A C → aux_sym_305 O B C := by
  rintro ⟨i, k, p, r, e⟩
  obtain ⟨j, q⟩ := ((aux_sym_5846 W B B b b).2 O o).1.exists
  have := ((aux_sym_5846 W A B a b).2 O o).2 aux_sym_1303 i j p q
  have := ((aux_sym_5846 W B C b c).2 O o).2 aux_sym_10091 j k q r
  exact ⟨j, k, q, r, by omega⟩
end join

theorem aux_decl_21 (aux_sym_5846 : auxDef_12031) (aux_sym_5035 : auxDef_12987 H) (aux_sym_8248 : auxDef_4486 H) (g : auxDef_14198 H) (st : auxDef_10267 H h) (aux_sym_10581 : AuxNs6134 h) (h_step_40029 : aux_sym_5329 H h) (n : ℕ) : auxDef_2880 H h n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rintro W O K₀ T aux_sym_10448 t rfl ⟨aux_sym_5270, le, h0, aux_sym_4537⟩
  by_cases u : auxDef_5644 O T
  swap
  · simp only [auxDef_5644, not_forall, not_not] at u
    obtain ⟨K, k, l, s⟩ := u
    obtain ⟨K₁, q⟩ := aux_sym_5035 W K k
    exact ((ih _ ((aux_sym_5846 W K T k t).1 l) W O K₁ K aux_sym_10448 k rfl q).trans aux_sym_5846 aux_sym_10448.1 k s).up aux_sym_5846 aux_sym_10448.1 q.1 aux_sym_5270 t
      (aux_sym_4537 _ (q.2.1.trans l.le) q.2.2.1) le
  rcases le.eq_or_lt with rfl | lt
  · obtain ⟨j, q⟩ := ((aux_sym_5846 W K₀ K₀ t t).2 O aux_sym_10448.1).1.exists
    exact ⟨j, j, q, q, rfl⟩
  obtain ⟨K, l, m⟩ := aux_le_lem_10440 aux_sym_5846 aux_sym_5270 t lt
  have q : auxDef_10583 H K₀ K := ⟨aux_sym_5270, l, h0, fun x a b => aux_sym_4537 x (a.trans m.2.2.1.le) b⟩
  have s := ih _ ((aux_sym_5846 W K T m.1 t).1 m.2.2.1) W O K₀ K aux_sym_10448 m.1 rfl q
  have aux_sym_7426 := g W K T m (st W O K₀ K T aux_sym_10448 m q s u) fun x a b => (aux_sym_4537 x a b).trans l
  rcases l.eq_or_lt with rfl | aux_sym_9148
  · exact absurd (aux_sym_4537 T le_rfl (aux_sym_8248 W _ T h0 aux_sym_7426)) lt.not_ge
  obtain ⟨K', l', m'⟩ := aux_le_lem_10440 aux_sym_5846 aux_sym_5270 m.1 aux_sym_9148
  have s' := s.up aux_sym_5846 aux_sym_10448.1 aux_sym_5270 m'.1 m.1 l' m'.2.2.1.le
  have hh : ∀ K₁ ≤ K, H W K₁ → K₁ ≤ K' := fun x a b => (q.2.2.2 x a b).trans l'
  by_cases r : auxDef_1317 K' K
  · exact absurd u (h_step_40029 st W O K' K T ih aux_sym_10448 m' r hh aux_sym_7426 s')
  · exact absurd u (aux_sym_10581 W O K' K T aux_sym_10448 (g W K' K m' r hh) aux_sym_7426 s')

end aux_sym_10601.W
