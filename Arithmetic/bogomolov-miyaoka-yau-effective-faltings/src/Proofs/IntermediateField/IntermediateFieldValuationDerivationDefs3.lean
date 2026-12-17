import Proofs.IntermediateField.IntermediateFieldValuationDerivation38

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18.aux_sym_4585

open Module AuxNs6291 IntermediateField AuxNs36
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false

structure AuxStruct3 : Prop where
  k : AuxStruct41
  aux_sym_3262 : AuxStruct222
  gen : auxDef_10629
  fld_1508 : AuxNs6834
  fld_1622 : AuxNs5430
  aux_sym_7170 : AuxNs6155
  flags : AuxNs4757
  aux_sym_9805 : AuxNs2090
  aux_sym_2811 : AuxNs3500
  fld_899 : AuxNs3953
  thin : AuxNs4436
  flag : AuxNs1487
  fld_57 : AuxNs2071
  twist : AuxNs3
  fld_49 : AuxNs2266
  mean : AuxNs4953
  adapted : AuxNs3227
  frames : AuxNs3628
  fld_65 : AuxNs5785
  span : Span
  ideal : AuxNs18.AuxNs58
  aux_sym_8134 : AuxNs897
  fld_2254 : AuxNs6907
  zeros : AuxNs3468
  fld_1500 : AuxNs5966
  aux_sym_4392 : AuxStruct10
  closure : AuxNs101
  aux_sym_10310 : AuxNs5574
  fld_2749 : AuxNs6753
  bounded : AuxNs18.aux_sym_388
  fld_815 : AuxNs2968
  glue : AuxNs1830
  aux_sym_3743 : AuxNs6799
  aux_sym_3110 : AuxNs1254
  aux_sym_6598 : AuxNs1722
  fld_112 : AuxNs5285
  fld_886 : AuxNs3114
  vert : auxDef_8210

def AuxNs3913 : Prop := valuationNnrealFinsetDef_3 fun L Ω F _ _ _ _ _ _ X b S M P => ∀ ω, (∀ β ∈ P, M.aux_sym_7899 b β ω) →
  ∃ N₀ > 0, ∀ N > 0, N₀ ∣ N → ∃ k, AuxNs215 b M P ω N k

def auxDef_11072 : Prop := valuationLinearMapNnrealDef fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ ω N k, AuxNs215 b M P ω N k →
  ∃ la, AuxNs4645 b M P ω io la

def auxDef_2810 : Prop := valuationNnrealFinsetDef_3 fun L Ω F _ _ _ _ _ _ X b S M P => ∀ N G (k : S.aux_sym_10325 → ℕ), 0 < N → aux_sym_6058 X M N G →
  (∀ β, k (S.aux_sym_2786 β) = k β) → (∀ β, k β ≤ N) → aux_sym_6058 X M (N * N) (G ^ N) ∧ ∀ ε : F, ε = 1 ∨ ε = -1 → ∀ q : S.aux_sym_10325 → F,
    (∀ β, q β = if β ∈ P ∨ S.aux_sym_2786 β ∈ P then M.par β + ε * M.par (S.aux_sym_2786 β) else 1) →
      AuxStruct59 M (fun β => G β ^ N * q β ^ k β) ∧ ∀ i, S.d i + 2 < auxDef_3817 M (fun β => G β ^ N * q β ^ k β) i

def AuxNs1240 {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {S : AuxNs5357 L} (M : AuxStruct121 Ω F S)
    (P : Finset S.aux_sym_10325) (G : S.aux_sym_10325 → F) (k : S.aux_sym_10325 → ℕ) : Prop := AuxStruct59 M G ∧ (∀ β, 1 ≤ k β) ∧ ∀ ε : F, ε = 1 ∨ ε = -1 →
  ∀ q : S.aux_sym_10325 → F, (∀ β, q β = if β ∈ P ∨ S.aux_sym_2786 β ∈ P then M.par β + ε * M.par (S.aux_sym_2786 β) else 1) →
    AuxStruct59 M (fun β => G β * q β ^ k β) ∧ ∀ i, S.d i + 2 < auxDef_3817 M (fun β => G β * q β ^ k β) i

def AuxNs163 : Prop := valuationNnrealFinsetDef_3 fun L Ω F _ _ _ _ _ _ X b S M P => ∀ G k, AuxNs1240 M P G k →
  (∃ J : Finset F, ∀ β V, aux_sym_6738 M P β V → J.sup V.valuation = V.valuation (G β * aux_sym_4166 M P β ^ k β)) ∧
  ∀ β₀, ∃ s : F, ∀ β V, aux_sym_6738 M P β V →
    (s - if β = β₀ ∨ S.aux_sym_2786 β = β₀ then G β₀ else 0) / (G β * aux_sym_4166 M P β ^ k β) ∈ V

def Lift : Prop := valuationLinearMapNnrealDef fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ f lam G k, AuxNs100 E M P io f lam →
  AuxNs1240 M P G k → ∃ Γ : Finset (aux_sym_5458 F ρ), ∀ β V, aux_sym_6738 M P β V →
    (Γ.sup fun g => V.valuation g.2) = V.valuation (G β * aux_sym_4166 M P β ^ k β / M.gen E.X β) ∧
    ∀ g ∈ Γ, g - g.2 • (lam β, 1) ∈ aux_sym_251 V (G β * aux_sym_4166 M P β ^ k β)
      (insert ((aux_sym_4166 M P β ^ 2)⁻¹ • up F (aux_sym_68 P io (1 : Fin ρ → Ω) β)) (aux_sym_241 F (1 : Fin ρ → Ω)))

def auxDef_6461 : Prop := valuationLinearMapNnrealDef fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ f lam n G k ω la τ,
  AuxNs100 E M P io f lam → aux_sym_6058 E.X M n G → AuxNs1240 M P G k → AuxNs4645 b M P ω io la →
    ∃ d d', FinsetStruct2 E.X M P τ lam G k io la d d'

def algHomDef_155 : Prop := valuationLinearMapNnrealDef fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ f lam G (c : L) d,
  AuxNs100 E M P io f lam → sum_aux_2 E b M (t - algebraMap L Ω c) lam → AuxNs6888 E.X M P (t - algebraMap L Ω c) lam G d →
    (∀ β ∈ P, b ((t - algebraMap L Ω c) * E.κ (io β)) ≤ M.v (S.aux_sym_2786 β).1 (M.par β)) ∧
    ∀ β (V : ValuationSubring F), (∀ a ∈ M.AuxStruct4 β, a ∈ V) →
      ((algebraMap Ω F (t - algebraMap L Ω c))⁻¹, 0) ∈ aux_sym_8292 E d ∧
      aux_sym_7793 E.κ (lam β, 1) ∈ aux_sym_251 V (M.gen E.X β) (aux_sym_8292 E d)

def valuationLinearMapAlgHomDef_2 (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [AuxNs699 Ω F] (_ : Ω)
    (ρ r : ℕ) (_ : Ext Ω F ρ r) (_ : Fin r → F →ₗ[Ω] Ω) (_ : Valuation Ω ℝ≥0) (S : AuxNs5357 L), AuxStruct121 Ω F S →
      Finset S.aux_sym_10325 → Ω → ℕ → ℕ → Finset (AuxNs5020 Ω F ρ) → Finset (AuxNs5020 Ω F ρ) → Prop) : Prop :=
  valuationLinearMapNnrealDef fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ f lam n N G k ω la (c : L) d d', AuxNs100 E M P io f lam →
    aux_sym_6058 E.X M n G → sum_aux_2 E b M (t - algebraMap L Ω c) lam → 0 < N → AuxNs215 b M P ω N k → AuxNs4645 b M P ω io la →
      FinsetStruct2 E.X M P (t - algebraMap L Ω c) lam G k io la d d' → p L Ω F t ρ r E ξ b S M P ω n N d d'

def auxDef_8886 : Prop := valuationLinearMapAlgHomDef_2 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P ω n N d d' => aux_sym_7570 E n d ∧ AuxNs5708 d d ∧ AuxNs5708 d d'

def algHomDef_35 : Prop := valuationLinearMapAlgHomDef_2 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P ω n N d d' =>
  (∀ V, AuxNs1608 b V → AuxNs3805 t E N b d d' V) ∧ ∃ c : L, ∀ v ∈ aux_decl_65 b d, b (E.κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1

def AuxNs1243 : Prop := valuationLinearMapAlgHomDef_2 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P ω n N d d' =>
  ∀ y, aux_sym_4185 E.X b M P ω ξ ≤ y → matrixDetSubmoduleDef_4 E b d (∑ β ∈ P, aux_sym_6360 (b ω) ^ 2 / M.aux_sym_272 β) y

def AuxNs1787 : Prop := valuationLinearMapAlgHomDef_2 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P ω n N d d' =>
  ∃ μ 𝒱, AuxNs20 t E n b d μ 𝒱 (N ^ 2 * ∑ β ∈ P, aux_sym_6360 (b ω) ^ 2 / M.aux_sym_272 β)

def AuxNs393 : Prop := auxDef_1259 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ m : Matrix (Fin ρ) (Fin ρ) Ω, m.det ≠ 0 →
  ∀ n N (b : aux_sym_3292 L t) d d' y, aux_sym_8606 L t (E.aux_sym_78 m) n N b.1 d d' y →
    aux_sym_8606 L t E n N b.1 (d.image (AuxNs5020.aux_sym_78 m)) (d'.image (AuxNs5020.aux_sym_78 m)) y

def auxDef_2936 : Prop := auxDef_1259 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b : aux_sym_3292 L t) (S : AuxNs5357 L) (M : AuxStruct121 Ω F S) P ω
  N G k y, AuxStruct266 E.X b.1 M P → 0 < N → aux_sym_6058 E.X M N G → AuxNs215 b.1 M P ω N k → aux_sym_4185 E.X b.1 M P ω ξ ≤ y →
    ∃ d d', aux_sym_8606 L t E (N * N) N b.1 d d' y

def AuxNs4456 : Prop := auxDef_1259 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ j, E.AuxNs177 L t j → ∀ (b b' : aux_sym_3292 L t) n N d d' y,
  b.AuxNs3684 j.τ b' → aux_sym_8606 L t E n N b'.1 d d' y → aux_sym_8606 L t E n N b.1 (d.image (AuxNs5020.aux_sym_192 j)) (d'.image (AuxNs5020.aux_sym_192 j)) y

def AuxNs407 : Prop := auxDef_1259 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b : aux_sym_3292 L t) n N d d' e e' y,
  aux_sym_8606 L t E n N b.1 d d' y → d ⊆ e → d' ⊆ e' → (∀ i ∈ e, i ∈ d ∨ AuxNs188 b.1 d i) → (∀ i ∈ e', auxDef_10414 b.1 d' i) →
    aux_sym_8606 L t E n N b.1 e e' y

def AuxStruct286 : Prop := auxDef_1259 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b : aux_sym_3292 L t) n N d d' y (c : Ω), c ≠ 0 →
  aux_sym_8606 L t E n N b.1 d d' y → aux_sym_8606 L t E n N b.1 (d.image (AuxNs5020.aux_sym_10448 c)) (d'.image (AuxNs5020.aux_sym_10448 c)) y

def AuxNs5089 : Prop := auxDef_1259 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b₀ : aux_sym_3292 L t) n N d d', 0 < N →
  AuxNs781 L t E n N b₀.1 d d' → AuxNs1717 fun b : aux_sym_3292 L t => AuxNs781 L t E n N b.1 d d' ∧ AuxNs18.AuxNs781 L t E n b.1 d

def aux_sym_388 : Prop := auxDef_1259 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b₀ b₁ : aux_sym_3292 L t) n N d d' e e',
  AuxNs781 L t E n N b₀.1 d d' → AuxNs781 L t E n N b₁.1 e e' → ∃ A : Finset Ω, ∀ (b : aux_sym_3292 L t) (c c' : Ω), c ≠ 0 →
    b.1 c' ≤ b.1 c → (∀ a ∈ A, b.1 (c' * a) ≤ b.1 c) → ∀ i ∈ e', auxDef_10414 b.1 (d'.image (AuxNs5020.aux_sym_10448 c)) (i.aux_sym_10448 c')

def auxDef_122 : Prop := auxDef_1259 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (φ : aux_sym_3292 L t → ℝ) (ε : ℝ), AuxNs46 φ →
  (∀ b, linearMapFinsetSumDef_2 L E.X b.1 ξ (φ b)) → 0 < ε → ∃ (y : aux_sym_3292 L t → ℝ) (n N : ℕ), 0 < N ∧ AuxNs46 y ∧
    aux_sym_181 y ≤ aux_sym_181 φ + ε ∧ ∀ b, ∃ d d', aux_sym_8606 L t E n N b.1 d d' (y b)

def auxDef_12271 : Prop := auxDef_1259 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (y : aux_sym_3292 L t → ℝ) n N, 0 < N → AuxNs46 y →
  (∀ b, ∃ d d', aux_sym_8606 L t E n N b.1 d d' (y b)) → ∃ d d', ∀ b, aux_sym_8606 L t E n N b.1 d d' (y b)

def AuxNs5070 : Prop := auxDef_1259 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (z : aux_sym_3292 L t → ℝ) (n : ℕ) d, AuxNs46 z →
  aux_sym_7570 E n d → (∀ b, ∃ z' μ 𝒱, z' ≤ z b ∧ AuxNs20 t E n b.1 d μ 𝒱 z') →
    AuxNs6603 L Ω (fun i : d => i.1.g.2) (AuxNs1384 L t E d (n + 1) z) ∧ AuxNs6603 L Ω (fun i : d => i.1.s) (AuxNs1384 L t E d n 0) ∧
      AuxNs6603 L Ω (fun q : E.l => q.1) (AuxNs1384 L t E d 3 0)

def AuxNs289 : Prop := linearMapAlgHomDef_5 fun L Ω F K _ _ _ _ _ _ _ _ _ t ρ r E B => ∀ (A A' : Derivation ℤ K K) n N d d', 0 < N →
  (∀ f, A (algebraMap F K f) = algebraMap F K (E.a f) ∧ A' (algebraMap F K f) = algebraMap F K (E.X.D f)) →
  (∀ b : aux_sym_3292 L t, AuxNs781 L t E n N b.1 d d') → ∀ (s : ℕ) (π : Matrix (Fin s) (Fin ρ) Ω) κ'
    (ν' : aux_sym_3292 L t → (Fin s → Ω) → ℝ≥0), AuxNs1126 ν' (⊤ : Submodule Ω (Fin s → Ω)) →
    (∀ b, ∀ v ∈ aux_decl_65 b.1 d, ν' b (π *ᵥ v) ≤ 1) → κ' ᵥ* π = E.κ → algHomFinsetDef_4 ν' κ' → aux_sym_7037 L Ω (aux_decl_230 t K E d) ∧
      ∃ P G G' Ψ, AuxStruct28 A A' κ' ν' P G G' Ψ N (aux_sym_10316 K d) (aux_sym_9065 t K E) ((1 / N : ℚ) • aux_decl_230 t K E d)

def AuxNs141 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K],
  (∀ (ι : Type) [Fintype ι] (s : ι → K), AuxNs1695 (aux_sym_205 s)) ∧ (∀ D D' : AuxNs190 K, AuxNs1695 D → AuxNs1695 D' → AuxNs1695 (D + D')) ∧
  (∀ (q : ℚ) (D : AuxNs190 K), 0 ≤ q → AuxNs1695 D → AuxNs1695 (q • D)) ∧ ∀ D : AuxNs190 K, ∃ D', AuxNs1695 D' ∧ AuxNs1695 (D' - D)

def finsetDef_3 : Prop := ∀ (K W : Type) [Field K] [IsAlgClosed K] [AddCommGroup W] [Module K W] (G₁ G₂ : Finset W)
  (D D₁ D₂ : AuxNs190 K), AuxNs1695 (D - D₁) → AuxNs1695 (D - D₂) → ∃ G : Finset W, ∀ V u u₁ aux_sym_2424, AuxStruct27 D V u → AuxStruct27 D₁ V u₁ →
    AuxStruct27 D₂ V aux_sym_2424 → aux_sym_5846 G V = aux_sym_251 V (u / u₁) G₁ ⊔ aux_sym_251 V (u / aux_sym_2424) G₂

def AuxNs404 : Prop := auxDef_6339 fun L Ω K _ _ _ _ _ t x => ∀ A A', DerivationAlgHomStruct L t x A A' → ∀ (r : ℕ) κ
  (ν : aux_sym_3292 L t → (Fin r → Ω) → ℝ≥0) P G G' Ψ N D aux_sym_9593 aux_sym_4950 Q, AuxStruct28 A A' κ ν P G G' Ψ N D aux_sym_9593 aux_sym_4950 → AuxNs1695 Q →
    AuxNs1695 (D - aux_sym_4950 + Q) → ∃ (H H' : _) (D' : _) (k : ℕ), AuxStruct242 A A' κ ν P H D' aux_sym_9593 aux_sym_4950 ∧
      Sub L Ω H H' D' (D - aux_sym_4950 + Q + (k : ℚ) • aux_sym_347 K t)

def matrixFinsetDef_14 : Prop := auxDef_6339 fun L Ω K _ _ _ _ _ t x => ∀ B, AlgHomFinsuppStruct L t x B → (∀ D, AuxNs1695 D → linearMapDef_14 L Ω B D) ∧
  ∀ (r : ℕ) (G G' : Finset (aux_sym_5458 K (r + 1))) D D' (ε : Matrix (Fin (r + 1)) (Fin (r + 1)) Ω) e M, Sub L Ω G G' D D' →
    matrixDef_333 ε e → AuxNs1675 L Ω G e M → linearMapDef_14 L Ω B (M (Fin.last r).castSucc - D + D')

def AuxNs3990 : Prop := nnrealFinsetDef_8 fun L Ω K _ _ _ _ _ t x r ν P G D aux_sym_9593 aux_sym_4950 => ∀ B z G' D', AlgHomFinsuppStruct L t x B →
  AuxNs2514 L t B (D' + aux_sym_4950) aux_sym_9593 aux_sym_4950 z → linearMapDef_14 L Ω B D' → Sub L Ω G G' D D' →
  (∀ i, 0 ≤ aux_sym_302 (Ω := Ω) ν (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) Ω) i) →
    B aux_sym_9593 aux_sym_9593 ≤ aux_sym_2348 ν (⊤ : Submodule Ω (Fin (r + 1) → Ω)) * B (aux_sym_347 K t) aux_sym_9593 + 3 * z

def auxDef_10057 : Prop := AuxStruct3 → AuxNs3913
def auxDef_3899 : Prop := AuxStruct3 → auxDef_11072
def auxDef_8024 : Prop := AuxStruct3 → auxDef_2810
def auxDef_9815 : Prop := AuxStruct3 → AuxNs163
def AuxNs3760 : Prop := AuxStruct3 → Lift
def auxDef_13738 : Prop := AuxStruct3 → AuxNs163 → Lift → auxDef_6461
def auxDef_14000 : Prop := AuxStruct3 → algHomDef_155
def auxDef_6601 : Prop := AuxStruct3 → auxDef_8886
def auxDef_13227 : Prop := AuxStruct3 → algHomDef_155 → algHomDef_35
def auxDef_2919 : Prop := AuxStruct3 → AuxNs1243
def auxDef_6482 : Prop := AuxStruct3 → AuxNs1787
def auxDef_10129 : Prop := AuxStruct3 → AuxNs393
def auxDef_3031 : Prop := AuxStruct3 → AuxNs4456
def auxDef_2817 : Prop := AuxStruct3 → AuxNs407
def auxDef_3791 : Prop := AuxStruct3 → AuxStruct286
def auxDef_9548 : Prop := AuxStruct3 → AuxNs5089
def auxDef_13717 : Prop := AuxStruct3 → aux_sym_388
def AuxNs4951 : Prop := AuxStruct3 → AuxNs3913 → auxDef_2936 → AuxNs4456 → auxDef_122
def auxDef_3858 : Prop := AuxStruct3 → AuxNs4456 → AuxNs407 → AuxStruct286 → AuxNs5089 → aux_sym_388 → auxDef_12271
def auxDef_12627 : Prop := AuxStruct3 → AuxNs5070
def auxDef_9046 : Prop := AuxStruct3 → AuxNs289
def auxDef_6894 : Prop := AuxNs141
def AuxNs4075 : Prop := finsetDef_3
def auxDef_2368 : Prop := AuxStruct3 → AuxNs141 → finsetDef_3 → AuxNs404
def auxDef_8211 : Prop := AuxStruct3 → matrixFinsetDef_14
def AuxNs6505 : Prop := AuxStruct3 → submoduleFinsetDef_5 → finsetSumDef_145 → matrixFinsetDef_14 → AuxNs3990

end aux_sym_5167.AuxNs6225.AuxNs18.aux_sym_4585
