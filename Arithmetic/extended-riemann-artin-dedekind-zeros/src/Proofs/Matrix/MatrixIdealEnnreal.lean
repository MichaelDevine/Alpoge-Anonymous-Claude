module
public import Proofs.Matrix.MatrixIdealPrimeExists
public import Proofs.Measure.MeasureMatrixTendstoMem3
public import Proofs.Matrix.MatrixFilterEnnrealEq5
public import Proofs.Matrix.MatrixSubmoduleEnnrealLe3
public import Proofs.Matrix.MatrixSubmoduleRingHom6
public import Proofs.NumberField.NumberFieldMatrixAlgHomEq3
public import Proofs.Matrix.MatrixSubmoduleLinearMapEqZero5

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : aux_sym_223) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem matrix_of_ideal_lem_2 {P N : ℕ} {a b : O} (h : a - b ∈ Ideal.span {(P : O) ^ N}) (k i : κ × D) :
    ((P : ℤ) ^ N) ∣ aux_decl_305 ω (a • (1 : Matrix κ κ O)) k i - aux_decl_305 ω (b • (1 : Matrix κ κ O)) k i := by
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp h
  refine ⟨ω.repr (d * (1 : Matrix κ κ O) k.1 i.1 * ω i.2) k.2, ?_⟩
  simp only [aux_decl_305, Matrix.smul_apply, smul_eq_mul]
  rw [← Finsupp.sub_apply, ← map_sub, ← sub_mul, ← sub_mul, ← hd]
  have e : d * (P : O) ^ N * (1 : Matrix κ κ O) k.1 i.1 * ω i.2
      = ((P : ℤ) ^ N) • (d * (1 : Matrix κ κ O) k.1 i.1 * ω i.2) := by
    rw [zsmul_eq_mul]; push_cast; ring
  rw [e, map_zsmul, Finsupp.smul_apply, smul_eq_mul]

theorem aux_le_lem_2931 (a : O) {S S' : T.Sub (κ × D)} (h : S ≤ S') : matrixDef_268 T ω a S ≤ matrixDef_268 T ω a S' :=
  AuxStruct26.Sub.aux_lem_91 _ h

theorem aux_eq_lem_12532 (a : O) (S S' : T.Sub (κ × D)) :
    matrixDef_268 T ω a (S ⊔ S') = matrixDef_268 T ω a S ⊔ matrixDef_268 T ω a S' :=
  AuxStruct26.Sub.of_matrix_lem_4 _ _ _

theorem aux_eq_lem_14149 (S : T.Sub (κ × D)) : matrixDef_268 T ω (0 : O) S = ⊥ := by
  have e : aux_decl_305 ω ((0 : O) • (1 : Matrix κ κ O)) = 0 := by
    ext p q; simp [aux_decl_305]
  simp only [matrixDef_268, matrixDef_296, e, AuxStruct26.Sub.matrix_eq_lem_244]

theorem aux_eq_lem_12704 (a b : O) (S : T.Sub (κ × D)) :
    matrixDef_268 T ω a (matrixDef_268 T ω b S) = matrixDef_268 T ω (a * b) S := by
  classical
  have e : aux_decl_305 ω (a • (1 : Matrix κ κ O)) * aux_decl_305 ω (b • (1 : Matrix κ κ O)) = aux_decl_305 ω ((a * b) • (1 : Matrix κ κ O)) := by
    rw [← aux_lem_30819, Matrix.smul_mul, Matrix.one_mul, smul_smul]
  simp only [matrixDef_268, matrixDef_296, AuxStruct26.Sub.aux_eq_lem_195, e]

theorem aux_le_lem_5879 (a b : O) (hab : a + b = 1) (X : T.Sub (κ × D)) :
    X ≤ matrixDef_268 T ω a X ⊔ matrixDef_268 T ω b X := by
  classical
  have h1 : aux_decl_305 ω (a • (1 : Matrix κ κ O)) + aux_decl_305 ω (b • (1 : Matrix κ κ O)) = 1 := by
    rw [← aux_lem_9901, ← add_smul, hab, one_smul, aux_lem_16731]
  rw [AuxStruct26.Sub.aux_iff_lem_969]
  intro x hx
  refine AuxStruct26.Sub.aux_iff_lem_4.mpr ⟨_, AuxStruct26.Sub.aux_sym_206.mpr ⟨x, hx, rfl⟩, _, AuxStruct26.Sub.aux_sym_206.mpr ⟨x, hx, rfl⟩, ?_⟩
  letI : Module ℤ T.W := T.mod
  rw [← aux_eq_lem_4112, h1, aux_sym_324]

theorem aux_eq_lem_13797 (P : Nat.Primes) (N : ℕ) :
    padicValInt (P : ℕ) (((P : ℕ) : ℤ) ^ N) = N := by
  haveI := Fact.mk P.2
  simp [padicValInt, Int.natAbs_pow, padicValNat.prime_pow]

theorem aux_lem_4531 {P : ℕ} {ε : ℕ → O} (hε : idealDef_36 P ε) : idealDef_36 P (fun N => 1 - ε N) := by
  intro N
  refine ⟨?_, ?_⟩
  · convert (hε N).1 using 1; ring
  · convert neg_mem (hε N).2 using 1; ring

theorem aux_eq_lem_7061 {ι : Type} [Fintype ι] {X Z : T.Sub ι} (Y : T.Sub ι) (h : X ≤ Z) :
    (X ⊔ Y) ⊓ Z = X ⊔ (Y ⊓ Z) := by
  refine le_antisymm ?_ (le_inf (sup_le_sup_left inf_le_left _) (sup_le h inf_le_right))
  rw [AuxStruct26.Sub.aux_iff_lem_969]
  intro x hx
  obtain ⟨hxy, hz⟩ := AuxStruct26.Sub.aux_iff_lem_49.mp hx
  obtain ⟨a, ha, b, hb, rfl⟩ := AuxStruct26.Sub.aux_iff_lem_4.mp hxy
  have h_step_42077 : b ∈ Z.1 := by
    have := sub_mem hz ((AuxStruct26.Sub.aux_iff_lem_969.mp h) a ha)
    rwa [add_sub_cancel_left] at this
  exact AuxStruct26.Sub.aux_iff_lem_4.mpr ⟨a, ha, b, AuxStruct26.Sub.aux_iff_lem_49.mpr ⟨hb, h_step_42077⟩, rfl⟩

theorem le_of_ideal_lem_31 {P : Nat.Primes} (hT : T.AuxNs4 P) {η : ℕ → O}
    {v : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (aux_sym_6589 : auxDef_8472 T ω η v) (a : O) (N : ℕ)
    (h : a * η N ∈ Ideal.span {((P : ℕ) : O) ^ N}) :
    matrixDef_268 T ω a (v κ) ≤ T.aux_sym_9569 N (T.o.pow (κ × D)) := by
  have h1 : v κ ≤ matrixDef_268 T ω (η N) (T.o.pow (κ × D)) ⊔ T.aux_sym_9569 N (T.o.pow (κ × D)) := by
    rw [← ((aux_sym_6589 κ).2 N)]; exact le_sup_left
  refine (aux_le_lem_2931 T ω a h1).trans ?_
  rw [aux_eq_lem_12532, aux_eq_lem_12704]
  refine sup_le ?_ (AuxNs5431.le_of_matrix_lem_178 (T := T) (N : ℝ) (aux_decl_305 ω (a • (1 : Matrix κ κ O))))
  have h2 := AuxNs4651.le_of_matrix_lem_61 (T := T) hT (c := ((P : ℕ) : ℤ) ^ N)
    (pow_ne_zero _ (by exact_mod_cast P.2.ne_zero))
    (t := aux_decl_305 ω ((a * η N) • (1 : Matrix κ κ O))) (t' := aux_decl_305 ω ((0 : O) • (1 : Matrix κ κ O)))
    (fun k i => matrix_of_ideal_lem_2 ω (by rwa [sub_zero]) k i) (le_refl (T.o.pow (κ × D)))
  rw [aux_eq_lem_13797] at h2
  refine h2.trans (sup_le ?_ le_rfl)
  have h3 := aux_eq_lem_14149 T ω (T.o.pow (κ × D))
  simp only [matrixDef_268, matrixDef_296] at h3
  rw [h3]
  exact bot_le

theorem le_of_ideal_lem_88 {P : Nat.Primes} (hT : T.AuxNs4 P) {η η' : ℕ → O}
    (hsum : ∀ N, η N + η' N = 1) (aux_sym_8200 : ∀ N, η N * η' N ∈ Ideal.span {((P : ℕ) : O) ^ N})
    {v v' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (aux_sym_6589 : auxDef_8472 T ω η v)
    (hv' : auxDef_8472 T ω η' v') (S : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (h_step_54115 : auxDef_13445 T ω S) :
    (S ⊔ v' κ) ⊓ v κ ≤ S := by
  have hmem : (S ⊔ v' κ) ⊓ v κ ∈ T.C (κ × D) :=
    (T.C _).inf_mem ((T.C _).sup_mem hS (hv' κ).1) (aux_sym_6589 κ).1
  refine aux_sym_223.aux_le_lem_7928 hmem hS fun N => ?_
  refine (aux_le_lem_5879 T ω (η N) (η' N) (hsum N) _).trans (sup_le ?_ ?_)
  · refine (aux_le_lem_2931 T ω _ inf_le_left).trans ?_
    rw [aux_eq_lem_12532]
    exact sup_le_sup (h_step_54115 _) (le_of_ideal_lem_31 T ω hT hv' _ N (aux_sym_8200 N))
  · exact ((aux_le_lem_2931 T ω _ inf_le_right).trans
      (le_of_ideal_lem_31 T ω hT aux_sym_6589 _ N (by rw [mul_comm]; exact aux_sym_8200 N))).trans le_sup_right

theorem aux_lem_1285 {P : Nat.Primes} (hT : T.AuxNs4 P) {ε : ℕ → O} (hε : idealDef_36 P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : auxDef_8472 T ω ε u)
    (hu' : auxDef_8472 T ω (fun N => 1 - ε N) u')
    (S : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (h_step_54115 : auxDef_13445 T ω S) (hSo : S ≤ T.o.pow (κ × D)) :
    S = (S ⊓ u κ) ⊔ (S ⊓ u' κ) := by
  have p1 : ∀ N, ε N * (1 - ε N) ∈ Ideal.span {((P : ℕ) : O) ^ N} := fun N => by
    convert neg_mem (hε N).1 using 1; ring
  have hA := le_of_ideal_lem_88 T ω hT (η := ε) (η' := fun N => 1 - ε N)
    (fun N => add_sub_cancel _ _) p1 hu hu' S hS h_step_54115
  have hB := le_of_ideal_lem_88 T ω hT (η := fun N => 1 - ε N) (η' := ε)
    (fun N => sub_add_cancel _ _) (fun N => by rw [mul_comm]; exact p1 N) hu' hu S hS h_step_54115
  have hc : (u κ ⊔ u' κ).1 = (T.o.pow (κ × D)).1 :=
    congrArg Subtype.val (aux_eq_lem_4007 T ω hT hε hu hu' (κ := κ)).1
  refine le_antisymm ?_ (sup_le inf_le_left inf_le_left)
  rw [AuxStruct26.Sub.aux_iff_lem_969]
  intro x hx
  have hxo : x ∈ (u κ ⊔ u' κ).1 := by
    rw [hc]; exact hSo hx
  obtain ⟨y, hy, z, hz, rfl⟩ := AuxStruct26.Sub.aux_iff_lem_4.mp hxo
  have hyS : y ∈ S.1 := hA (AuxStruct26.Sub.aux_iff_lem_49.mpr
    ⟨AuxStruct26.Sub.aux_iff_lem_4.mpr ⟨y + z, hx, -z, neg_mem hz, by abel⟩, hy⟩)
  have h_step_3067 : z ∈ S.1 := hB (AuxStruct26.Sub.aux_iff_lem_49.mpr
    ⟨AuxStruct26.Sub.aux_iff_lem_4.mpr ⟨y + z, hx, -y, neg_mem hy, by abel⟩, hz⟩)
  exact AuxStruct26.Sub.aux_iff_lem_4.mpr ⟨y, AuxStruct26.Sub.aux_iff_lem_49.mpr ⟨hyS, hy⟩, z, AuxStruct26.Sub.aux_iff_lem_49.mpr ⟨h_step_3067, hz⟩, rfl⟩

theorem aux_eq_lem_13667 {P : Nat.Primes} (hT : T.AuxNs4 P) {ε : ℕ → O} (hε : idealDef_36 P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : auxDef_8472 T ω ε u)
    (hu' : auxDef_8472 T ω (fun N => 1 - ε N) u')
    (S S' : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (h_step_54115 : auxDef_13445 T ω S) (hSo : S ≤ T.o.pow (κ × D))
    (hS' : S' ∈ T.C (κ × D)) (h_step_44618 : auxDef_13445 T ω S') (h_step_11432 : S' ≤ T.o.pow (κ × D)) :
    (S ⊔ S') ⊓ u κ = (S ⊓ u κ) ⊔ (S' ⊓ u κ) := by
  have hc := aux_eq_lem_4007 T ω hT hε hu hu' (κ := κ)
  have e1 := aux_lem_1285 T ω hT hε hu hu' S hS h_step_54115 hSo
  have e2 := aux_lem_1285 T ω hT hε hu hu' S' hS' h_step_44618 h_step_11432
  have hX : (S ⊓ u κ) ⊔ (S' ⊓ u κ) ≤ u κ := sup_le inf_le_right inf_le_right
  have hY : ((S ⊓ u' κ) ⊔ (S' ⊓ u' κ)) ⊓ u κ = ⊥ :=
    eq_bot_iff.mpr ((inf_le_inf_right _ (sup_le inf_le_right inf_le_right)).trans
      (le_of_eq (by rw [inf_comm, hc.2])))
  have aux_sym_7858 : S ⊔ S' = ((S ⊓ u κ) ⊔ (S' ⊓ u κ)) ⊔ ((S ⊓ u' κ) ⊔ (S' ⊓ u' κ)) := by
    conv_lhs => rw [e1, e2]
    exact sup_sup_sup_comm _ _ _ _
  rw [aux_sym_7858, aux_eq_lem_7061 T _ hX, hY, sup_bot_eq]

theorem eq_of_matrix_lem_595 {P : Nat.Primes} (hT : T.AuxNs4 P) {ε : ℕ → O} (hε : idealDef_36 P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : auxDef_8472 T ω ε u)
    (hu' : auxDef_8472 T ω (fun N => 1 - ε N) u')
    (t : Matrix κ' κ O) (S : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (h_step_54115 : auxDef_13445 T ω S) (hSo : S ≤ T.o.pow (κ × D)) :
    matrixDef_296 T ω t S ⊓ u κ' = matrixDef_296 T ω t (S ⊓ u κ) := by
  have hc := aux_eq_lem_4007 T ω hT hε hu hu' (κ := κ')
  have e1 := aux_lem_1285 T ω hT hε hu hu' S hS h_step_54115 hSo
  have hX : matrixDef_296 T ω t (S ⊓ u κ) ≤ u κ' :=
    (AuxStruct26.Sub.aux_lem_91 _ inf_le_right).trans (le_of_matrix_lem_93 T ω hT hε hu t)
  have hY : matrixDef_296 T ω t (S ⊓ u' κ) ≤ u' κ' :=
    (AuxStruct26.Sub.aux_lem_91 _ inf_le_right).trans (le_of_matrix_lem_93 T ω hT (aux_lem_4531 hε) hu' t)
  have e2 : matrixDef_296 T ω t S = matrixDef_296 T ω t (S ⊓ u κ) ⊔ matrixDef_296 T ω t (S ⊓ u' κ) := by
    conv_lhs => rw [e1]
    exact AuxStruct26.Sub.of_matrix_lem_4 _ _ _
  have aux_sym_7858 : matrixDef_296 T ω t (S ⊓ u' κ) ⊓ u κ' = ⊥ :=
    eq_bot_iff.mpr ((inf_le_inf_right _ hY).trans (le_of_eq (by rw [inf_comm, hc.2])))
  rw [e2, aux_eq_lem_7061 T _ hX, aux_sym_7858, sup_bot_eq]

theorem aux_eq_lem_3477 {P : Nat.Primes} (hT : T.AuxNs4 P) {ε : ℕ → O} (hε : idealDef_36 P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : auxDef_8472 T ω ε u)
    (hu' : auxDef_8472 T ω (fun N => 1 - ε N) u')
    (S S' : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (h_step_54115 : auxDef_13445 T ω S) (hSo : S ≤ T.o.pow (κ × D))
    (hS' : S' ∈ T.C (κ × D)) (h_step_44618 : auxDef_13445 T ω S') (h_step_11432 : S' ≤ T.o.pow (κ × D)) (hle : S' ≤ S) :
    T.rel S S' = T.rel (S ⊓ u κ) (S' ⊓ u κ) + T.rel (S ⊓ u' κ) (S' ⊓ u' κ) := by
  have hc := (aux_eq_lem_4007 T ω hT hε hu hu' (κ := κ)).2
  have aux_sym_8253 : ∀ {A B : T.Sub (κ × D)}, A ≤ u κ → B ≤ u' κ → A ⊓ B = ⊥ := fun hA hB =>
    eq_bot_iff.mpr ((inf_le_inf hA hB).trans (le_of_eq hc))
  have h_step_26865 : S' ⊓ u κ ≤ S ⊓ u κ := inf_le_inf_right _ hle
  have h_step_16517 : S' ⊓ u' κ ≤ S ⊓ u' κ := inf_le_inf_right _ hle
  have h_step_43655 : (S ⊓ u' κ) ⊓ (S ⊓ u κ) = ⊥ := by rw [inf_comm]; exact aux_sym_8253 inf_le_right inf_le_right
  have h_step_28465 : (S' ⊓ u κ) ⊓ (S ⊓ u' κ) = ⊥ := aux_sym_8253 inf_le_right inf_le_right
  have e1 := aux_lem_1285 T ω hT hε hu hu' S hS h_step_54115 hSo
  have e2 := aux_lem_1285 T ω hT hε hu hu' S' hS' h_step_44618 h_step_11432
  have a1 : (S ⊓ u κ) ⊔ (S ⊓ u' κ) = (S ⊓ u κ) ⊔ ((S' ⊓ u κ) ⊔ (S ⊓ u' κ)) := by
    rw [← sup_assoc, sup_eq_left.mpr h_step_26865]
  have a2 : (S' ⊓ u κ) ⊔ (S ⊓ u' κ) = (S ⊓ u' κ) ⊔ ((S' ⊓ u κ) ⊔ (S' ⊓ u' κ)) := by
    rw [sup_left_comm, sup_eq_left.mpr h_step_16517]
  have c1 : T.rel ((S ⊓ u κ) ⊔ (S ⊓ u' κ)) ((S' ⊓ u κ) ⊔ (S ⊓ u' κ)) = T.rel (S ⊓ u κ) (S' ⊓ u κ) := by
    rw [a1, AuxNs2399.aux_eq_lem_15046]
    refine AuxNs2399.aux_eq_lem_146 _ ?_
    rw [inf_comm, aux_eq_lem_7061 T _ h_step_26865, h_step_43655, sup_bot_eq, inf_eq_right.mpr h_step_26865]
  have c2 : T.rel ((S' ⊓ u κ) ⊔ (S ⊓ u' κ)) ((S' ⊓ u κ) ⊔ (S' ⊓ u' κ)) =
      T.rel (S ⊓ u' κ) (S' ⊓ u' κ) := by
    rw [a2, AuxNs2399.aux_eq_lem_15046]
    refine AuxNs2399.aux_eq_lem_146 _ ?_
    rw [inf_comm, sup_comm, aux_eq_lem_7061 T _ h_step_16517, h_step_28465, sup_bot_eq, inf_eq_right.mpr h_step_16517]
  calc T.rel S S' = T.rel ((S ⊓ u κ) ⊔ (S ⊓ u' κ)) ((S' ⊓ u κ) ⊔ (S' ⊓ u' κ)) := by
        rw [← e1, ← e2]
    _ = _ := T.rel_add (sup_le_sup_left h_step_16517 _) (sup_le_sup_right h_step_26865 _)
    _ = _ := by rw [c1, c2]

theorem aux_eq_lem_1034 {P : Nat.Primes} (hT : T.AuxNs4 P) {ε : ℕ → O} (hε : idealDef_36 P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : auxDef_8472 T ω ε u)
    (hu' : auxDef_8472 T ω (fun N => 1 - ε N) u')
    (S S' : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (h_step_54115 : auxDef_13445 T ω S) (hSo : S ≤ T.o.pow (κ × D))
    (hS' : S' ∈ T.C (κ × D)) (h_step_44618 : auxDef_13445 T ω S') (h_step_11432 : S' ≤ T.o.pow (κ × D)) :
    T.rel S S' = T.rel (S ⊓ u κ) (S' ⊓ u κ) + T.rel (S ⊓ u' κ) (S' ⊓ u' κ) := by
  have hI : S ⊓ S' ∈ T.C (κ × D) := (T.C _).inf_mem hS hS'
  have hIs : auxDef_13445 T ω (S ⊓ S') := fun a =>
    (AuxStruct26.Sub.le_of_matrix_lem_2 _ S S').trans (inf_le_inf (h_step_54115 a) (h_step_44618 a))
  have aux_sym_6612 : T.rel S S' = T.rel S (S ⊓ S') := AuxNs2399.aux_eq_lem_146 _ (by rw [← inf_assoc, inf_idem])
  have r1 : ∀ v : T.Sub (κ × D), T.rel (S ⊓ v) (S' ⊓ v) = T.rel (S ⊓ v) ((S ⊓ S') ⊓ v) := fun v =>
    AuxNs2399.aux_eq_lem_146 _ (by rw [inf_assoc S S' v, ← inf_assoc (S ⊓ v) S, inf_right_comm S v S, inf_idem])
  rw [aux_sym_6612, r1 (u κ), r1 (u' κ)]
  exact aux_eq_lem_3477 T ω hT hε hu hu' S (S ⊓ S') hS h_step_54115 hSo hI hIs (inf_le_left.trans hSo) inf_le_left

end aux_sym_9833.Field
