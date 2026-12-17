module
public import Proofs.Galois.GaloisNumberFieldMatrix37
public import Proofs.Galois.GaloisNumberFieldMatrixLe20
public import Proofs.Galois.GaloisNumberFieldMatrixEq25
public import Proofs.Galois.GaloisNumberFieldMatrix28
public import Proofs.Matrix.MatrixIdealEnnreal
public import Proofs.NumberField.NumberFieldMatrixAlgHomEq3
public import Proofs.Measure.MeasureMatrixTendstoMem3
public import Proofs.Matrix.MatrixFilterEnnrealEq5
public import Proofs.Matrix.MatrixSubmoduleEnnrealLe3
public import Proofs.Matrix.MatrixSubmoduleLinearMapEqZero5

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace aux_sym_9833.Field.GaloisNumberFieldNs122
open aux_sym_4249 aux_sym_9833.Field

section Closed
variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : aux_sym_223) (ω : Module.Basis D ℤ O)

theorem matrix_of_ideal_lem {κ : Type} [Fintype κ] [DecidableEq κ] {P N : ℕ} {a b : O}
    (h : a - b ∈ Ideal.span {(P : O) ^ N}) (k i : κ × D) :
    ((P : ℤ) ^ N) ∣ aux_decl_305 ω (a • (1 : Matrix κ κ O)) k i - aux_decl_305 ω (b • (1 : Matrix κ κ O)) k i := by
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp h
  refine ⟨ω.repr (d * (1 : Matrix κ κ O) k.1 i.1 * ω i.2) k.2, ?_⟩
  simp only [aux_decl_305, Matrix.smul_apply, smul_eq_mul]
  rw [← Finsupp.sub_apply, ← map_sub, ← sub_mul, ← sub_mul, ← hd]
  have e : d * (P : O) ^ N * (1 : Matrix κ κ O) k.1 i.1 * ω i.2
      = ((P : ℤ) ^ N) • (d * (1 : Matrix κ κ O) k.1 i.1 * ω i.2) := by
    rw [zsmul_eq_mul]; push_cast; ring
  rw [e, map_zsmul, Finsupp.smul_apply, smul_eq_mul]

theorem aux_eq_lem_12584 {κ : Type} [Fintype κ] [DecidableEq κ] (S : T.Sub (κ × D)) :
    matrixDef_268 T ω (0 : O) S = ⊥ := by
  have e : aux_decl_305 ω ((0 : O) • (1 : Matrix κ κ O)) = 0 := by
    ext p q; simp [aux_decl_305]
  simp only [matrixDef_268, matrixDef_296, e, AuxStruct26.Sub.matrix_eq_lem_244]

theorem aux_eq_lem_1851 {κ : Type} [Fintype κ] [DecidableEq κ] (a b : O) (S : T.Sub (κ × D)) :
    matrixDef_268 T ω a (matrixDef_268 T ω b S) = matrixDef_268 T ω (a * b) S := by
  classical
  have e : aux_decl_305 ω (a • (1 : Matrix κ κ O)) * aux_decl_305 ω (b • (1 : Matrix κ κ O)) =
      aux_decl_305 ω ((a * b) • (1 : Matrix κ κ O)) := by
    rw [← aux_lem_30819, Matrix.smul_mul, Matrix.one_mul, smul_smul]
  simp only [matrixDef_268, matrixDef_296, AuxStruct26.Sub.aux_eq_lem_195, e]

theorem aux_eq_lem_8228 (P : Nat.Primes) (N : ℕ) :
    padicValInt (P : ℕ) (((P : ℕ) : ℤ) ^ N) = N := by
  haveI := Fact.mk P.2
  simp [padicValInt, Int.natAbs_pow, padicValNat.prime_pow]

theorem le_of_ideal_lem_5 {κ : Type} [Fintype κ] [DecidableEq κ] {P : Nat.Primes} (hT : T.AuxNs4 P)
    {η : ℕ → O} {v : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (aux_sym_6589 : auxDef_8472 T ω η v) (a : O) (N : ℕ)
    (h : a * η N ∈ Ideal.span {((P : ℕ) : O) ^ N}) :
    matrixDef_268 T ω a (v κ) ≤ T.aux_sym_9569 N (T.o.pow (κ × D)) := by
  have h1 : v κ ≤ matrixDef_268 T ω (η N) (T.o.pow (κ × D)) ⊔ T.aux_sym_9569 N (T.o.pow (κ × D)) := by
    rw [← ((aux_sym_6589 κ).2 N)]; exact le_sup_left
  refine (AuxStruct26.Sub.aux_lem_91 _ h1).trans ?_
  rw [AuxStruct26.Sub.of_matrix_lem_4]
  change matrixDef_268 T ω a (matrixDef_268 T ω (η N) (T.o.pow (κ × D))) ⊔ _ ≤ _
  rw [aux_eq_lem_1851]
  refine sup_le ?_ (AuxNs5431.le_of_matrix_lem_178 (T := T) (N : ℝ) (aux_decl_305 ω (a • (1 : Matrix κ κ O))))
  have h2 := AuxNs4651.le_of_matrix_lem_61 (T := T) hT (c := ((P : ℕ) : ℤ) ^ N)
    (pow_ne_zero _ (by exact_mod_cast P.2.ne_zero))
    (t := aux_decl_305 ω ((a * η N) • (1 : Matrix κ κ O))) (t' := aux_decl_305 ω ((0 : O) • (1 : Matrix κ κ O)))
    (fun k i => matrix_of_ideal_lem ω (by rwa [sub_zero]) k i) (le_refl (T.o.pow (κ × D)))
  rw [aux_eq_lem_8228] at h2
  refine h2.trans (sup_le ?_ le_rfl)
  have h3 := aux_eq_lem_12584 T ω (T.o.pow (κ × D))
  simp only [matrixDef_268, matrixDef_296] at h3
  rw [h3]
  exact bot_le

theorem of_matrix_ideal_lem_5 [IsDedekindDomain O] {P : Nat.Primes} (hT : T.AuxNs4 P) {ε : ℕ → O}
    (hε : idealDef_36 P ε) (𝔓 : Ideal O) [𝔓.IsPrime] (val : O → ℕ)
    (aux_sym_1515 : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : O) = 1)
    (aux_sym_3785 : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (h_step_53303 : Ideal O), h_step_53303.IsPrime → ((P : ℕ) : O) ∈ h_step_53303 → h_step_53303 ≠ 𝔓 → ε N ∈ h_step_53303 ^ N)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : auxDef_8472 T ω ε u)
    (hu' : auxDef_8472 T ω (fun N => 1 - ε N) u') {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ]
    [DecidableEq κ'] (t : Matrix κ' κ O) (B : T.Sub (κ × D)) (hB : B ∈ T.C (κ × D)) (hBs : auxDef_13445 T ω B)
    (h_step_1106 : B ≤ T.o.pow (κ × D)) :
    T.rel (B.map (aux_decl_305 ω (ε 1 • t))) (T.aux_sym_9569 1 (T.o.pow (κ' × D))) =
      T.rel (matrixDef_296 T ω t (B ⊓ u κ)) (T.aux_sym_9569 1 (u κ')) := by
  classical
  have hε' : idealDef_36 (P : ℕ) (fun N => 1 - ε N) := by
    intro N
    refine ⟨?_, ?_⟩
    · convert (hε N).1 using 1; ring
    · convert neg_mem (hε N).2 using 1; ring
  have aux_sym_8036 : (1 : O) ∉ 𝔓 := fun h1 => (inferInstance : 𝔓.IsPrime).ne_top ((Ideal.eq_top_iff_one _).2 h1)
  have he1 : ε 1 - 1 ∈ 𝔓 := by simpa using aux_sym_3785 1
  have h_step_20657 : ε 1 ∉ 𝔓 := fun hm => aux_sym_8036 (by have := 𝔓.sub_mem hm he1; rwa [sub_sub_cancel] at this)
  have h_step_20740 : ε 1 ≠ 0 := fun h0 => h_step_20657 (h0 ▸ 𝔓.zero_mem)
  have aux_sym_10642 : val (ε 1) = 0 := by
    by_contra aux_sym_6589
    exact h_step_20657 (by simpa using (aux_sym_1515 _ h_step_20740 1).2 (Nat.one_le_iff_ne_zero.2 aux_sym_6589))
  have aux_sym_10764 := aux_lem_30762 T ω hT hε hu (κ := κ)
  have hvp := aux_lem_30762 T ω hT hε hu (κ := κ')
  have hcompl := aux_eq_lem_4007 T ω hT hε hu hu' (κ := κ')
  have h_step_53770 : B ⊓ u κ ∈ T.C (κ × D) := Sublattice.inf_mem hB aux_sym_10764.1.1
  have hs : matrixDef_268 T ω (ε 1) (B ⊓ u κ) = B ⊓ u κ := by
    rw [eq_of_ideal_lem_45 T ω hT hε 𝔓 val aux_sym_1515 hP aux_sym_3785 hε0 hu (B ⊓ u κ) h_step_53770 (aux_lem_28661 hBs aux_sym_10764.2) 0
      (by rw [neg_zero, aux_sym_223.aux_eq_lem_845 aux_sym_10764.1.1]; exact inf_le_right) (ε 1) h_step_20740, aux_sym_10642, Nat.cast_zero,
      aux_sym_223.aux_eq_lem_845 h_step_53770]
  have hX1 : (B ⊓ u κ).map (aux_decl_305 ω (ε 1 • t)) = matrixDef_296 T ω t (B ⊓ u κ) := by
    have e1 : ε 1 • t = t * (ε 1 • (1 : Matrix κ κ O)) := by rw [Matrix.mul_smul, Matrix.mul_one]
    rw [e1, aux_lem_30819, ← AuxStruct26.Sub.aux_eq_lem_195]
    change matrixDef_296 T ω t (matrixDef_268 T ω (ε 1) (B ⊓ u κ)) = _
    rw [hs]
  have h_step_19503 : matrixDef_296 T ω t (B ⊓ u κ) ≤ u κ' :=
    (AuxStruct26.Sub.aux_lem_91 _ inf_le_right).trans (le_of_matrix_lem_93 T ω hT hε hu t)
  have h_step_47429 : (B ⊓ u' κ).map (aux_decl_305 ω (ε 1 • t)) ≤ u' κ' :=
    (AuxStruct26.Sub.aux_lem_91 _ inf_le_right).trans (le_of_matrix_lem_93 T ω hT hε' hu' (ε 1 • t))
  have h_step_12301 : (B ⊓ u' κ).map (aux_decl_305 ω (ε 1 • t)) ≤ T.aux_sym_9569 1 (T.o.pow (κ' × D)) := by
    have e2 : ε 1 • t = (ε 1 • (1 : Matrix κ' κ' O)) * t := by rw [Matrix.smul_mul, Matrix.one_mul]
    rw [e2, aux_lem_30819, ← AuxStruct26.Sub.aux_eq_lem_195]
    refine (AuxStruct26.Sub.aux_lem_91 _ ((AuxStruct26.Sub.aux_lem_91 _ inf_le_right).trans
      (le_of_matrix_lem_93 T ω hT hε' hu' t))).trans ?_
    have aux_sym_8200 : ε 1 * (1 - ε 1) ∈ Ideal.span {((P : ℕ) : O) ^ 1} := by
      convert neg_mem (hε 1).1 using 1; ring
    have := le_of_ideal_lem_5 T ω (κ := κ') hT hu' (ε 1) 1 aux_sym_8200
    rw [Nat.cast_one] at this
    exact this
  have hX : B.map (aux_decl_305 ω (ε 1 • t)) = matrixDef_296 T ω t (B ⊓ u κ) ⊔ (B ⊓ u' κ).map (aux_decl_305 ω (ε 1 • t)) := by
    conv_lhs => rw [aux_lem_1285 T ω hT hε hu hu' B hB hBs h_step_1106]
    rw [AuxStruct26.Sub.of_matrix_lem_4, hX1]
  have h_step_4508 : B.map (aux_decl_305 ω (ε 1 • t)) ∈ T.C (κ' × D) := T.matrix_fld_28 _ B hB
  have hXs : auxDef_13445 T ω (B.map (aux_decl_305 ω (ε 1 • t))) := of_matrix_lem_53 (ε 1 • t) hBs
  have h_step_51372 : B.map (aux_decl_305 ω (ε 1 • t)) ≤ T.o.pow (κ' × D) :=
    (AuxStruct26.Sub.aux_lem_91 _ h_step_1106).trans (le_of_matrix_lem_50 _)
  have h_step_12561 : T.aux_sym_9569 1 (T.o.pow (κ' × D)) ∈ T.C (κ' × D) := T.aux_sym_7336 1 _ aux_sym_223.aux_mem_lem_2553
  have hPs : auxDef_13445 T ω (T.aux_sym_9569 1 (T.o.pow (κ' × D))) := fun a =>
    AuxNs5431.le_of_matrix_lem_178 (T := T) 1 _
  have h_step_24241 : T.aux_sym_9569 1 (T.o.pow (κ' × D)) ≤ T.o.pow (κ' × D) := T.aux_sym_2354 1 zero_le_one _ aux_sym_223.aux_mem_lem_2553
  have hm1 : (matrixDef_296 T ω t (B ⊓ u κ) ⊔ (B ⊓ u' κ).map (aux_decl_305 ω (ε 1 • t))) ⊓ u κ' = matrixDef_296 T ω t (B ⊓ u κ) := by
    rw [sup_inf_assoc_of_le _ h_step_19503]
    have e : (B ⊓ u' κ).map (aux_decl_305 ω (ε 1 • t)) ⊓ u κ' = ⊥ := by
      rw [eq_bot_iff, ← hcompl.2]
      exact le_inf inf_le_right (inf_le_left.trans h_step_47429)
    rw [e, sup_bot_eq]
  have aux_sym_3668 : (matrixDef_296 T ω t (B ⊓ u κ) ⊔ (B ⊓ u' κ).map (aux_decl_305 ω (ε 1 • t))) ⊓ u' κ' =
      (B ⊓ u' κ).map (aux_decl_305 ω (ε 1 • t)) := by
    rw [sup_comm, sup_inf_assoc_of_le _ h_step_47429]
    have e : matrixDef_296 T ω t (B ⊓ u κ) ⊓ u' κ' = ⊥ := by
      rw [eq_bot_iff, ← hcompl.2]
      exact le_inf (inf_le_left.trans h_step_19503) inf_le_right
    rw [e, sup_bot_eq]
  have hp1 : T.aux_sym_9569 1 (T.o.pow (κ' × D)) ⊓ u κ' = T.aux_sym_9569 1 (u κ') := by
    rw [inf_comm]; exact hvp.1.2.2 1 zero_le_one
  have aux_sym_6647 : T.rel ((B ⊓ u' κ).map (aux_decl_305 ω (ε 1 • t))) (T.aux_sym_9569 1 (T.o.pow (κ' × D)) ⊓ u' κ') = 0 := by
    have hle : (B ⊓ u' κ).map (aux_decl_305 ω (ε 1 • t)) ≤ T.aux_sym_9569 1 (T.o.pow (κ' × D)) ⊓ u' κ' := le_inf h_step_12301 h_step_47429
    rw [AuxNs2399.aux_eq_lem_146 _ (show (B ⊓ u' κ).map (aux_decl_305 ω (ε 1 • t)) ⊓ (T.aux_sym_9569 1 (T.o.pow (κ' × D)) ⊓ u' κ') =
      (B ⊓ u' κ).map (aux_decl_305 ω (ε 1 • t)) ⊓ (B ⊓ u' κ).map (aux_decl_305 ω (ε 1 • t)) by rw [inf_idem, inf_eq_left.2 hle]),
      AuxNs2399.aux_eq_zero_lem_1373]
  rw [aux_eq_lem_1034 T ω hT hε hu hu' _ _ h_step_4508 hXs h_step_51372 h_step_12561 hPs h_step_24241, hX, hm1, aux_sym_3668, hp1, aux_sym_6647, add_zero]

end Closed

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) (p : aux_sym_360 L)
  {u u' : ∀ (κ : Type) [Fintype κ], (h.A.pl p.1.P).T.Sub (κ × h.D)} {f : ℕ}
  (aux_sym_10660 : AuxNs521 (h.A.pl p.1.P).T h.ω p.1.P p.1.aux_decl_50 u f)

theorem of_matrix_ideal_lem (ε : ℕ → 𝓞 L) (hε : idealDef_36 p.1.P ε) (aux_sym_3785 : ∀ N : ℕ, ε N - 1 ∈ p.1.aux_decl_50 ^ N)
    (hε0 : ∀ (N : ℕ) (h_step_53303 : Ideal (𝓞 L)), h_step_53303.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ h_step_53303 → h_step_53303 ≠ p.1.aux_decl_50 →
      ε N ∈ h_step_53303 ^ N)
    (hu : auxDef_8472 (h.A.pl p.1.P).T h.ω ε u) (hu' : auxDef_8472 (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.aux_decl_50) = (p.1.P : ℕ) ^ f) {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    (h.A.pl p.1.P).T.aux_sym_332 ((h.A.aux_sym_2528 p.1.P (h.e κ S)).map (aux_decl_305 h.ω (ε 1 • t))) =
      (f : ℝ) * aux_sym_10660.T'.aux_sym_332 (aux_sym_10660.iso κ' (((aux_sym_10660.iso κ).symm (h.auxDef_1904 p aux_sym_10660 S)).map t)) := by
  classical
  haveI : p.1.aux_decl_50.IsPrime := RingHom.ker_isPrime p.1.ι
  have hT : (h.A.pl p.1.P).T.AuxNs4 p.1.P := h.aux_lem_16573 p.1.P
  have aux_sym_5952 := Ext.eq_of_ideal_card_lem_3 h p aux_sym_10660 ε hε aux_sym_3785 hε0 hu hu' hcard S
  have h_step_44554 := (h.A.fld_288 p.1.P (h.e κ S)).1
  have hBs := h.aux_lem_20121 p.1.P S
  have h_step_33604 : (f : ℝ) * aux_sym_10660.T'.aux_sym_332 (aux_sym_10660.iso κ' (((aux_sym_10660.iso κ).symm (h.auxDef_1904 p aux_sym_10660 S)).map t)) =
      ((h.A.pl p.1.P).T.rel (matrixDef_296 (h.A.pl p.1.P).T h.ω t (h.A.aux_sym_2528 p.1.P (h.e κ S) ⊓ u κ))
        ((h.A.pl p.1.P).T.aux_sym_9569 1 (u κ'))).toReal := by
    rw [aux_sym_223.aux_sym_332, ← aux_sym_5952, ← aux_sym_10660.matrix_fld_10, ← aux_sym_10660.fld_102 κ', ← aux_sym_10660.aux_sym_8449 1 (aux_sym_10660.T'.o.pow κ') aux_sym_223.aux_mem_lem_2553, aux_sym_10660.ennreal_nnreal_fld,
      ENNReal.toReal_mul, ENNReal.toReal_natCast]
  rw [h_step_33604, aux_sym_223.aux_sym_332]
  congr 1
  exact of_matrix_ideal_lem_5 (h.A.pl p.1.P).T h.ω hT hε p.1.aux_decl_50 aux_sym_10660.val aux_sym_10660.aux_sym_1310 aux_sym_10660.fld_2623 aux_sym_3785 hε0 hu hu' t _
    h_step_44554.1 hBs h_step_44554.2.1

end aux_sym_9833.Field.GaloisNumberFieldNs122
