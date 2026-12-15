module
public import Proofs.CoreArithmetic.AbcStatementTower

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

def IsComputableEqPred64 : Prop := Computable₂ AbcStatement.tower

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
