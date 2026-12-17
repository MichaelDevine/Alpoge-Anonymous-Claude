module
public import Proofs.Derivation.DerivationRingHomZmod

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs60

structure aux_sym_2482 (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] where
  base : B →+* R
  red : S →+* K
  aux_sym_6228 : ∀ b, red (algebraMap B S b) = algebraMap R K (base b)
  injective : Function.Injective (algebraMap R K)
  fld_630 : Algebra.adjoin R (Set.range red) = ⊤
  lt : n < n'
  aux_sym_4269 : ι → Subalgebra B S
  aux_sym_7565 : ι → Subalgebra R K
  overlap : ι → ι → Subalgebra R K
  pole : ι → K
  origin : ι
  aux_sym_622 : ∀ c, pole c ∈ aux_sym_7565 c
  fld_2150 : pole origin = 1
  aux_sym_9511 : ∀ c, ∀ v ∈ aux_sym_4269 c, red v ∈ aux_sym_7565 c
  fld_421 : ∀ c c', aux_sym_7565 c ≤ overlap c c'
  fld_2070 : ∀ c c', aux_sym_7565 c' ≤ overlap c c'
  exists_unit : ∀ c v, ∃ τ ∈ aux_sym_4269 c, IsUnit τ ∧ τ * v ∈ aux_sym_4269 c
  fld_2215 : ∀ c c', ∀ v ∈ aux_sym_4269 c, ∃ τ ∈ aux_sym_4269 c', τ * v ∈ aux_sym_4269 c' ∧
    ∃ θ ∈ overlap c c', θ * red τ = 1
  smooth : ∀ c, Algebra.FormallySmooth B (aux_sym_4269 c)
  derivation_fld : Fin g → Derivation B S S
  field : Fin g → Derivation R K K
  fld_181 : ∀ a v, field a (red v) = red (derivation_fld a v)
  fld_2992 : ∀ a c, ∀ z ∈ aux_sym_7565 c, field a z ∈ aux_sym_7565 c
  coframe : Fin g → Ω[S⁄B]
  expand : ∀ v, KaehlerDifferential.D B S v = ∑ a, derivation_fld a v • coframe a
  dual : ∀ c a, ∃ (m : ℕ) (u v : Fin m → S), (∀ i, u i ∈ aux_sym_4269 c ∧ v i ∈ aux_sym_4269 c) ∧
    ∀ b, ∑ i, u i * derivation_fld b (v i) = if a = b then 1 else 0
  cech : ∀ h : ι → K, (∀ c c', h c - h c' ∈ overlap c c') →
    ∃ z : K, ∀ c, pole c ^ n * (h c - z) ∈ aux_sym_7565 c

namespace aux_sym_2482

variable {g n n' : ℕ} {ι B S R K B' S' R' K' : Type} [CommRing B] [CommRing S] [CommRing R]
  [CommRing K] [Algebra B S] [Algebra R K] [CommRing B'] [CommRing S'] [CommRing R']
  [CommRing K'] [Algebra B' S'] [Algebra R' K']

def aux_decl_58 (𝒟 : aux_sym_2482 g n n' ι B S R K) (m : ℕ) : Submodule R K where
  carrier := {z | ∀ c, 𝒟.pole c ^ m * z ∈ 𝒟.aux_sym_7565 c}
  add_mem' ha hb c := by rw [mul_add]; exact add_mem (ha c) (hb c)
  zero_mem' c := by rw [mul_zero]; exact zero_mem _
  smul_mem' r z hz c := by rw [mul_smul_comm]; exact (𝒟.aux_sym_7565 c).smul_mem (hz c) r

def aux_sym_4531 (𝒟 : aux_sym_2482 g n n' ι B S R K) : Submodule R (Fin g → K) :=
  Submodule.pi Set.univ fun _ => 𝒟.aux_decl_58 n'

theorem aux_mem_lem_2242 (𝒟 : aux_sym_2482 g n n' ι B S R K) (a : Fin g) (c : ι) {z : K}
    (hz : 𝒟.pole c ^ n * z ∈ 𝒟.aux_sym_7565 c) : 𝒟.pole c ^ n' * 𝒟.field a z ∈ 𝒟.aux_sym_7565 c := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt 𝒟.lt
  have key : 𝒟.pole c ^ n' * 𝒟.field a z = 𝒟.pole c ^ j * (𝒟.pole c * 𝒟.field a (𝒟.pole c ^ n * z)
      - n * (𝒟.pole c ^ n * z) * 𝒟.field a (𝒟.pole c)) := by
    subst hj
    rcases n with _ | n <;> simp [Derivation.leibniz_pow] <;> ring
  rw [key]
  exact mul_mem (pow_mem (𝒟.aux_sym_622 c) j) (sub_mem
    (mul_mem (𝒟.aux_sym_622 c) (𝒟.fld_2992 a c _ hz))
    (mul_mem (mul_mem (natCast_mem _ n) hz) (𝒟.fld_2992 a c _ (𝒟.aux_sym_622 c))))

def linearMapDef_2 (𝒟 : aux_sym_2482 g n n' ι B S R K) : 𝒟.aux_decl_58 n →ₗ[R] 𝒟.aux_sym_4531 where
  toFun z := ⟨fun a => 𝒟.field a z, fun a _ c => 𝒟.aux_mem_lem_2242 a c (z.2 c)⟩
  map_add' z w := by ext a; simp
  map_smul' r z := by ext a; simp

structure AuxNs1031 (p : ℕ) (𝒟 : aux_sym_2482 g n n' ι B S R K) (ε : R) (δ : B → R) (δ' : S → K) :
    Prop where
  alg_hom_fld_31 : AuxNs1965 p 𝒟.red (algebraMap R K ε) δ'
  map_algebraMap : ∀ b, δ' (algebraMap B S b) = algebraMap R K (δ b)
  fld_1015 : ∀ c, ∀ v ∈ 𝒟.aux_sym_4269 c, 𝒟.pole c ^ n * δ' v ∈ 𝒟.aux_sym_7565 c

def AuxNs664 (p : ℕ) (𝒟 : aux_sym_2482 g n n' ι B S R K) (ε : R) (δ : B → R) (ϖ : Fin g → 𝒟.aux_sym_4531) :
    Prop :=
  ∃ δ' : S → K, 𝒟.AuxNs1031 p ε δ δ' ∧ ∀ v b,
    algebraMap R K ε * 𝒟.red v ^ (p - 1) * 𝒟.field b (𝒟.red v) + 𝒟.field b (δ' v) =
      ∑ a, 𝒟.field a (𝒟.red v) ^ p * (ϖ a : Fin g → K) b

structure AuxStruct202 (𝒟 : aux_sym_2482 g n n' ι B S R K) (h_step_43268 : aux_sym_2482 g n n' ι B' S' R' K') where
  aux_sym_9295 : R →+* R'
  onFun : K →+* K'
  matrix : Matrix (Fin g) (Fin g) R'
  alg_hom_fld_15 : ∀ r, onFun (algebraMap R K r) = algebraMap R' K' (aux_sym_9295 r)
  fld_2804 : ∀ c, ∀ z ∈ 𝒟.aux_sym_7565 c, onFun z ∈ h_step_43268.aux_sym_7565 c
  fld_1696 : ∀ c, onFun (𝒟.pole c) = h_step_43268.pole c
  sum_fld_2 : ∀ b z, h_step_43268.field b (onFun z) = ∑ a, matrix b a • onFun (𝒟.field a z)

structure AuxStruct150 (𝒟 : aux_sym_2482 g n n' ι B S R K) (h_step_43268 : aux_sym_2482 g n n' ι B' S' R' K')
    extends 𝒟.AuxStruct202 h_step_43268 where
  onBase : B →+* B'
  ring_hom_fld_5 : S →+* S'
  alg_hom_fld_37 : ∀ b, ring_hom_fld_5 (algebraMap B S b) = algebraMap B' S' (onBase b)
  fld_2688 : ∀ v, h_step_43268.red (ring_hom_fld_5 v) = onFun (𝒟.red v)
  fld_1017 : ∀ c, ∀ v ∈ 𝒟.aux_sym_4269 c, ring_hom_fld_5 v ∈ h_step_43268.aux_sym_4269 c

def AuxStruct202.aux_sym_169 (𝒟 : aux_sym_2482 g n n' ι B S R K) : 𝒟.AuxStruct202 𝒟 where
  aux_sym_9295 := .id _
  onFun := .id _
  matrix := 1
  alg_hom_fld_15 _ := rfl
  fld_2804 _ _ h := h
  fld_1696 _ := rfl
  sum_fld_2 b z := by simp [Matrix.one_apply]

structure RingHomAlgHomIUnionStruct (𝒟 : aux_sym_2482 g n n' ι B S R K) where
  fld_600 : ℤ → Set B
  degree : ℤ → Set S
  algebraMap_mem : ∀ d, ∀ b ∈ fld_600 d, algebraMap B S b ∈ degree d
  i_union_fld_3 : AddSubgroup.closure (⋃ d, fld_600 d) = ⊤
  i_union_fld : AddSubgroup.closure (⋃ d, degree d) = ⊤
  fld_2468 : ∀ c, ∀ v ∈ 𝒟.aux_sym_4269 c,
    v ∈ AddSubgroup.closure ((⋃ d, degree d) ∩ 𝒟.aux_sym_4269 c)
  twist : ∀ (V : Type) [CommRing V] (ξ : S →+* V) (τ : Vˣ),
    ∃ aux_sym_444 : S →+* V, ∀ d, ∀ v ∈ degree d, aux_sym_444 v = (τ ^ d : Vˣ) * ξ v

variable {𝒟 : aux_sym_2482 g n n' ι B S R K} {h_step_43268 : aux_sym_2482 g n n' ι B' S' R' K'}

theorem AuxStruct202.aux_mem_lem_1763 (φ : 𝒟.AuxStruct202 h_step_43268) {m : ℕ} {z : K}
    (hz : z ∈ 𝒟.aux_decl_58 m) : φ.onFun z ∈ h_step_43268.aux_decl_58 m := fun c => by
  rw [← φ.fld_1696, ← map_pow, ← map_mul]; exact φ.fld_2804 c _ (hz c)

def AuxStruct202.push (φ : 𝒟.AuxStruct202 h_step_43268) (ω : 𝒟.aux_sym_4531) : h_step_43268.aux_sym_4531 :=
  ⟨fun b => ∑ a, φ.matrix b a • φ.onFun ((ω : Fin g → K) a), fun _ _ =>
    Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (φ.aux_mem_lem_1763 (ω.2 a trivial))⟩

@[simp] theorem AuxStruct202.aux_eq_lem_13195 (ω : 𝒟.aux_sym_4531) : (AuxStruct202.aux_sym_169 𝒟).push ω = ω := by
  ext b; simp [AuxStruct202.push, AuxStruct202.aux_sym_169, Matrix.one_apply]

theorem AuxStruct202.aux_eq_lem_6142 (φ : 𝒟.AuxStruct202 h_step_43268) (z : 𝒟.aux_decl_58 n) :
    φ.push (𝒟.linearMapDef_2 z) = h_step_43268.linearMapDef_2 ⟨φ.onFun z, φ.aux_mem_lem_1763 z.2⟩ := by
  ext b; exact (φ.sum_fld_2 b z).symm

def AuxStruct202.AuxNs664 (p : ℕ) (φ : 𝒟.AuxStruct202 h_step_43268) (ε' : R') (δ' : B → R')
    (h_step_43885 : Fin g → h_step_43268.aux_sym_4531) : Prop :=
  ∃ η : S → K', AuxNs1965 p (φ.onFun.comp 𝒟.red) (algebraMap R' K' ε') η ∧
    (∀ b, η (algebraMap B S b) = algebraMap R' K' (δ' b)) ∧
    (∀ c, ∀ v ∈ 𝒟.aux_sym_4269 c, h_step_43268.pole c ^ n * η v ∈ h_step_43268.aux_sym_7565 c) ∧
    ∀ v b, algebraMap R' K' ε' * φ.onFun (𝒟.red v) ^ (p - 1) * h_step_43268.field b (φ.onFun (𝒟.red v)) +
      h_step_43268.field b (η v) = ∑ a, h_step_43268.field a (φ.onFun (𝒟.red v)) ^ p * (h_step_43885 a : Fin g → K') b

theorem AuxNs664.aux_sym_169 {p : ℕ} {ε : R} {δ : B → R} {ϖ : Fin g → 𝒟.aux_sym_4531}
    (h : 𝒟.AuxNs664 p ε δ ϖ) : (AuxStruct202.aux_sym_169 𝒟).AuxNs664 p ε δ ϖ :=
  let ⟨η, hη, e⟩ := h
  ⟨η, hη.alg_hom_fld_31, hη.map_algebraMap, hη.fld_1015, e⟩

theorem AuxNs664.aux_sym_254 {p : ℕ} {ε' : R'} {δ' : B' → R'} {h_step_43885 : Fin g → h_step_43268.aux_sym_4531}
    (h : h_step_43268.AuxNs664 p ε' δ' h_step_43885) (φ : 𝒟.AuxStruct150 h_step_43268) :
    φ.toAuxStruct202.AuxNs664 p ε' (fun b => δ' (φ.onBase b)) h_step_43885 := by
  obtain ⟨η, hη, e⟩ := h
  refine ⟨fun v => η (φ.ring_hom_fld_5 v), ?_, fun b => ?_,
    fun c v aux_sym_6589 => hη.fld_1015 c _ (φ.fld_1017 c v aux_sym_6589), fun v b => ?_⟩
  · have := hη.alg_hom_fld_31.comp φ.ring_hom_fld_5
    rwa [show h_step_43268.red.comp φ.ring_hom_fld_5 = φ.onFun.comp 𝒟.red from RingHom.ext φ.fld_2688] at this
  · simp only [φ.alg_hom_fld_37, hη.map_algebraMap]
  · simpa only [φ.fld_2688] using e (φ.ring_hom_fld_5 v) b

theorem AuxStruct150.aux_eq_lem_3021 (φ : 𝒟.AuxStruct150 h_step_43268) (b : B) :
    h_step_43268.base (φ.onBase b) = φ.aux_sym_9295 (𝒟.base b) :=
  h_step_43268.injective <| by
    rw [← h_step_43268.aux_sym_6228, ← φ.alg_hom_fld_37, φ.fld_2688, 𝒟.aux_sym_6228,
      φ.alg_hom_fld_15]

structure aux_sym_5061 (𝒟 : aux_sym_2482 g n n' ι B S R K) (J L : Type) where
  func : J → 𝒟.aux_decl_58 n
  form : L → 𝒟.aux_sym_4531 →ₗ[R] R

namespace aux_sym_5061

variable {J L σ A : Type} [CommRing A] {r : ℕ} (μ : 𝒟.aux_sym_5061 J L)

def aux_sym_77 (y : R →+* A) (ω : 𝒟.aux_sym_4531) : L → A := fun l => y (μ.form l ω)

def auxDef_11137 (y : R →+* A) (β : Fin r → J) (γ : Fin g ⊕ Fin r → L) (u : Fin g → L → A) : A :=
  (Matrix.of fun i j : Fin g ⊕ Fin r =>
    Sum.elim u (fun b => μ.aux_sym_77 y (𝒟.linearMapDef_2 (μ.func (β b)))) j (γ i)).det

noncomputable def polynomial [Fintype σ] (β : Fin r → J) (γ : Fin g ⊕ Fin r → L)
    (h_step_16134 : Fin g → 𝒟.aux_sym_4531) (ϖ : σ → Fin g → 𝒟.aux_sym_4531) : MvPolynomial σ R :=
  μ.auxDef_11137 MvPolynomial.C β γ fun a => μ.aux_sym_77 MvPolynomial.C (h_step_16134 a) +
    ∑ s, (MvPolynomial.X s : MvPolynomial σ R) • μ.aux_sym_77 MvPolynomial.C (ϖ s a)

def AuxStruct11 [Fintype L] : Prop := ∃ ω : L → 𝒟.aux_sym_4531, ∀ η, η = ∑ l, μ.form l η • ω l

def AuxNs178 (μ' : h_step_43268.aux_sym_5061 J L) (φ : 𝒟.AuxStruct202 h_step_43268) (u v : R') : Prop :=
  (∀ j, φ.onFun (μ.func j) = u • (μ'.func j : K')) ∧
    ∀ l ω, φ.aux_sym_9295 (μ.form l ω) = v * μ'.form l (φ.push ω)

theorem eq_of_ring_hom_lem_442 {A' : Type} [CommRing A'] (ψ : A →+* A') (y : R →+* A) (β : Fin r → J)
    (γ : Fin g ⊕ Fin r → L) (u : Fin g → L → A) :
    ψ (μ.auxDef_11137 y β γ u) = μ.auxDef_11137 (ψ.comp y) β γ fun a l => ψ (u a l) := by
  rw [auxDef_11137, RingHom.map_det]
  congr 1
  ext i j
  cases j <;> rfl

theorem mvpoly_eval_of_ring_hom_lem [Fintype σ] (y : R →+* A) (t : σ → A) (β : Fin r → J)
    (γ : Fin g ⊕ Fin r → L) (h_step_16134 : Fin g → 𝒟.aux_sym_4531) (ϖ : σ → Fin g → 𝒟.aux_sym_4531) :
    MvPolynomial.eval₂ y t (μ.polynomial β γ h_step_16134 ϖ) =
      μ.auxDef_11137 y β γ fun a => μ.aux_sym_77 y (h_step_16134 a) + ∑ s, t s • μ.aux_sym_77 y (ϖ s a) := by
  rw [← MvPolynomial.coe_eval₂Hom, polynomial, eq_of_ring_hom_lem_442, MvPolynomial.eval₂Hom_comp_C]
  congr 1
  ext a l
  simp [aux_sym_77]

end aux_sym_5061

end aux_sym_2482

structure AuxNs1260 (O : Type) {B σ : Type} [CommRing O] [CommRing B] [Algebra O B] [Fintype σ]
    [DecidableEq σ] (f : σ → B) (W : B) where
  part : σ → Derivation O B B
  aux_sym_4559 : ∀ i j, part i (f j) = if i = j then W else 0
  expand : ∀ b, W • KaehlerDifferential.D O B b = ∑ i, part i b • KaehlerDifferential.D O B (f i)

namespace AuxNs1260

variable {O B R σ : Type} [CommRing O] [CommRing B] [CommRing R] [Algebra O B] [Fintype σ]
  [DecidableEq σ] {f : σ → B} {W : B}

def ringHomDef_48 (p : ℕ) (F : AuxNs1260 O f W) (π : B →+* R) (i : σ) (b : B) : R := π (F.part i b) ^ p

def ringHomSumDef_5 (p : ℕ) (F : AuxNs1260 O f W) (π : B →+* R) (δ : B → R) (b : B) : R :=
  π W ^ p * δ b - ∑ i, δ (f i) * F.ringHomDef_48 p π i b

end AuxNs1260

def aux_sym_2482.auxDef_13043 (p : ℕ) {g n n' : ℕ} {ι B S R K σ : Type} [CommRing B] [CommRing S]
    [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] [Fintype σ] [DecidableEq σ]
    (𝒟 : aux_sym_2482 g n n' ι B S R K) {f : σ → B} {W : B} (F : AuxNs1260 ℤ f W) (δ : B → R)
    (h_step_16134 : Fin g → 𝒟.aux_sym_4531) (ϖ : σ → Fin g → 𝒟.aux_sym_4531) : Prop :=
  𝒟.AuxNs664 p (𝒟.base W ^ p) (F.ringHomSumDef_5 p 𝒟.base δ) h_step_16134 ∧
    ∀ i, 𝒟.AuxNs664 p 0 (F.ringHomDef_48 p 𝒟.base i) (ϖ i)

end aux_sym_5167.aux_sym_6953.AuxNs60
